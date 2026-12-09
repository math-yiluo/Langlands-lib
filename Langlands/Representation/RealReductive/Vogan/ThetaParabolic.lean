import Langlands.Representation.RealReductive.Vogan.CharacterData
import Langlands.Representation.RealReductive.Vogan.CohomologicalInduction
import Langlands.Representation.RealReductive.Pair

/-! # The real Levi and pair maps of a θ-stable parabolic

The adjoint normalizer is the real Levi subgroup. The projection to its complexified Lie
algebra defines the nilradical in the root description. The natural inclusions of pairs
specify the determinant twist, coinduction and derived Zuckerman functor.
-/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive

open Langlands.Archimedean HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- A real reductive realization of an actual subgroup with the restricted embedding and
involution. Its real Lie algebra lies in that of the ambient group. -/
structure RealReductiveSubgroup (R : RealReductiveGroup 𝔸 G) (S : Subgroup G) where
  group : RealReductiveGroup 𝔸 S
  toUnits_eq : group.toUnits = R.toUnits.comp S.subtype
  dagger_eq : group.dagger = R.dagger
  lie_le : group.lieAlgebra ≤ R.lieAlgebra

namespace RealReductiveSubgroup

variable {S : Subgroup G} (D : RealReductiveSubgroup R S)

/-- The real Lie algebra inclusion of the subgroup. -/
def lieInclusion : D.group.lieAlgebra →ₗ⁅ℝ⁆ R.lieAlgebra := LieSubalgebra.inclusion D.lie_le

/-- The complex extension of the real Lie algebra inclusion. -/
def complexInclusion : D.group.complexLieAlgebra →ₗ⁅ℂ⁆ R.complexLieAlgebra where
  toLinearMap := D.lieInclusion.toLinearMap.baseChange ℂ
  map_lie' {X Y} := by
    change D.lieInclusion.toLinearMap.baseChange ℂ ⁅X, Y⁆ =
      ⁅D.lieInclusion.toLinearMap.baseChange ℂ X, D.lieInclusion.toLinearMap.baseChange ℂ Y⁆
    induction X using TensorProduct.inductionOn with
    | tmul z X =>
      induction Y using TensorProduct.inductionOn with
      | tmul t Y =>
        simp only [LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.baseChange_tmul,
          LieHom.coe_toLinearMap, LieHom.map_lie]
      | add Y Z hY hZ => rw [lie_add (z ⊗ₜ[ℝ] X) Y Z, map_add, hY, hZ, map_add, lie_add]
    | add X Z hX hZ => simp only [add_lie, map_add, hX, hZ]

@[simp] theorem complexInclusion_tmul (z : ℂ) (X : D.group.lieAlgebra) :
    D.complexInclusion (z ⊗ₜ[ℝ] X) = z ⊗ₜ[ℝ] D.lieInclusion X := rfl

/-- The maximal compact subgroup consists of the elements in the ambient maximal compact. -/
theorem mem_maximalCompact (s : S) :
    s ∈ D.group.maximalCompact ↔ (s : G) ∈ R.maximalCompact := by
  rw [D.group.mem_maximalCompact_iff_dagger_mul_self, R.mem_maximalCompact_iff_dagger_mul_self,
    D.dagger_eq, D.toUnits_eq]
  rfl

/-- The inclusion of the maximal compact subgroup in the ambient maximal compact subgroup. -/
def compactInclusion : D.group.maximalCompact →* R.maximalCompact :=
  (S.subtype.comp D.group.maximalCompact.subtype).codRestrict R.maximalCompact
    fun k => (D.mem_maximalCompact k).mp k.2

theorem continuous_compactInclusion : Continuous D.compactInclusion :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- The complex Lie algebra inclusion intertwines the compact adjoint actions. -/
theorem map_pairAdjoint (k : D.group.maximalCompact) (X : D.group.complexLieAlgebra) :
    D.complexInclusion (D.group.pairAdjoint k X) = R.pairAdjoint (D.compactInclusion k)
      (D.complexInclusion X) := by
  induction X using TensorProduct.inductionOn with
  | tmul z X =>
    simp only [RealReductiveGroup.pairAdjoint_tmul, complexInclusion_tmul]
    congr 1
    apply Subtype.ext
    change (D.group.maximalCompactAdjoint k X : 𝔸) =
      (R.maximalCompactAdjoint (D.compactInclusion k) (D.lieInclusion X) : 𝔸)
    rw [D.group.coe_maximalCompactAdjoint, R.coe_maximalCompactAdjoint, D.toUnits_eq]
    rfl
  | add X Y hX hY => simp only [map_add, hX, hY]

/-- The complex Lie algebra inclusion maps the compact Lie algebra into the ambient one. -/
theorem map_kAlgebra (X : D.group.complexLieAlgebra) (hX : X ∈ D.group.kAlgebra) :
    D.complexInclusion X ∈ R.kAlgebra := by
  change X ∈ D.group.kAlgebra.toSubmodule at hX
  rw [D.group.kAlgebra_toSubmodule_eq_span] at hX
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Y, hY, rfl⟩ := hx
    have h : D.lieInclusion Y ∈ R.realKAlgebra := by
      rw [R.mem_realKAlgebra]
      simpa [D.dagger_eq, lieInclusion] using (D.group.mem_realKAlgebra.mp hY)
    rw [← LieSubalgebra.mem_toSubmodule, R.kAlgebra_toSubmodule_eq_span]
    exact Submodule.subset_span ⟨D.lieInclusion Y, h, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using R.kAlgebra.add_mem hx hy
  | smul z x _ hx => simpa only [map_smul] using R.kAlgebra.smul_mem z hx

end RealReductiveSubgroup

/-- The real normalizer of a complex Lie subalgebra for the complexified adjoint action. -/
def RealReductiveGroup.complexLieNormalizer (R : RealReductiveGroup 𝔸 G)
    (Q : LieSubalgebra ℂ R.complexLieAlgebra) : Subgroup G where
  carrier := {g | ∀ X, R.complexAdjoint g X ∈ Q ↔ X ∈ Q}
  one_mem' X := by rw [map_one]; rfl
  mul_mem' {g h} hg hh X := by
    rw [map_mul, lieEquiv_mul_apply, hg, hh]
  inv_mem' {g} hg X := by
    have h := (hg (R.complexAdjoint g⁻¹ X)).symm
    rwa [← lieEquiv_mul_apply, ← map_mul, mul_inv_cancel, map_one] at h

/-- The `c`-eigenspace of the adjoint action of `iZ`, for a real compact vector `Z`. -/
private def compactAdjointEigenspace (R : RealReductiveGroup 𝔸 G) (Z : R.realKAlgebra) (c : ℝ) :
    Submodule ℂ R.complexLieAlgebra :=
  LinearMap.ker (LieAlgebra.ad ℂ R.complexLieAlgebra (Complex.I ⊗ₜ[ℝ] (Z : R.lieAlgebra)) -
    (c : ℂ) • LinearMap.id)

/-- The Levi and nilradical data of a θ-stable parabolic, specified by the zero
and positive eigenspaces of a compact adjoint grading. -/
structure VoganThetaParabolic (R : RealReductiveGroup 𝔸 G) where
  lie : LieSubalgebra ℂ R.complexLieAlgebra
  thetaStable : lie.toSubmodule.map (R.lieCartan.baseChange ℂ) = lie.toSubmodule
  levi : RealReductiveSubgroup R (R.complexLieNormalizer lie)
  leviInLie : ∀ X, levi.complexInclusion X ∈ lie
  projection : lie →ₗ⁅ℂ⁆ levi.group.complexLieAlgebra
  projectionOnLevi : ∀ X, projection ⟨levi.complexInclusion X, leviInLie X⟩ = X
  projectionAd : ∀ (k : levi.group.maximalCompact) (X : lie),
    projection ⟨R.complexAdjoint (k : R.complexLieNormalizer lie) X,
      (k.1.2 (X : R.complexLieAlgebra)).mpr X.2⟩ = levi.group.pairAdjoint k (projection X)
  compactGrading : ∃ Z : R.realKAlgebra,
    (⨆ c : ℝ, compactAdjointEigenspace R Z c) = ⊤ ∧
    LinearMap.range levi.complexInclusion.toLinearMap = compactAdjointEigenspace R Z 0 ∧
    (LinearMap.ker projection.toLinearMap).map lie.toSubmodule.subtype =
      ⨆ c : {c : ℝ // 0 < c}, compactAdjointEigenspace R Z c

namespace VoganThetaParabolic

variable (Q : VoganThetaParabolic R)

/-- The Levi Lie algebra inclusion into the parabolic. -/
def leviToLie : Q.levi.group.complexLieAlgebra →ₗ⁅ℂ⁆ Q.lie where
  toLinearMap := Q.levi.complexInclusion.toLinearMap.codRestrict Q.lie.toSubmodule Q.leviInLie
  map_lie' := fun {X Y} => Subtype.ext (LieHom.map_lie Q.levi.complexInclusion X Y)

/-- The ambient compact adjoint action agrees with complexified conjugation. -/
theorem pairAdjoint_eq_complexAdjoint (k : R.maximalCompact) (X : R.complexLieAlgebra) :
    R.pairAdjoint k X = R.complexAdjoint (k : G) X := by
  induction X using TensorProduct.inductionOn with
  | tmul z X => rfl
  | add X Y hX hY => simp only [map_add, hX, hY]

/-- The parabolic is stable under the compact factor of its real Levi. -/
theorem pairAdjoint_mem_lie (k : Q.levi.group.maximalCompact) (X : Q.lie) :
    R.pairAdjoint (Q.levi.compactInclusion k) X ∈ Q.lie := by
  rw [pairAdjoint_eq_complexAdjoint]
  exact (k.1.2 (X : R.complexLieAlgebra)).mpr X.2

/-- The adjoint action of `B = L ∩ K` on the ambient complex Lie algebra. -/
def intermediateAdjoint : Representation ℂ Q.levi.group.maximalCompact R.complexLieAlgebra :=
  R.pairAdjoint.comp Q.levi.compactInclusion

/-- The pair `(𝔤, L ∩ K)` used between the two right adjoints. -/
def intermediatePair : HarishChandraPair Q.levi.group.maximalCompact R.complexLieAlgebra where
  kAlgebra := Q.levi.group.kAlgebra.map Q.levi.complexInclusion
  realForm := R.harishChandraPair.realForm
  ad := Q.intermediateAdjoint
  ad_lie k X Y := R.pairAdjoint_lie (Q.levi.compactInclusion k) X Y
  ad_mem_kAlgebra k _ hX := by
    obtain ⟨Y, hY, rfl⟩ := hX
    exact ⟨Q.levi.group.pairAdjoint k Y, Q.levi.group.pairAdjoint_mem_kAlgebra k hY,
      Q.levi.map_pairAdjoint k Y⟩
  IsTangent γ X := R.IsPairTangent (fun t => Q.levi.compactInclusion (γ t)) X

/-- The adjoint action of `B = L ∩ K` on the parabolic. -/
def parabolicAdjoint : Representation ℂ Q.levi.group.maximalCompact Q.lie :=
  Q.intermediateAdjoint.subrepresentation Q.lie.toSubmodule
    (fun k X hX => Q.pairAdjoint_mem_lie k ⟨X, hX⟩)

/-- The pair `(𝔮, L ∩ K)` with the restricted adjoint action and tangent vectors. -/
def parabolicPair : HarishChandraPair Q.levi.group.maximalCompact Q.lie where
  kAlgebra := Q.levi.group.kAlgebra.map Q.leviToLie
  realForm := Q.lie.subtype ⁻¹' R.harishChandraPair.realForm
  ad := Q.parabolicAdjoint
  ad_lie k X Y := Subtype.ext (R.pairAdjoint_lie (Q.levi.compactInclusion k) X Y)
  ad_mem_kAlgebra k _ hX := by
    obtain ⟨Y, hY, rfl⟩ := hX
    exact ⟨Q.levi.group.pairAdjoint k Y, Q.levi.group.pairAdjoint_mem_kAlgebra k hY,
      Subtype.ext (Q.levi.map_pairAdjoint k Y)⟩
  IsTangent γ X := Q.intermediatePair.IsTangent γ X

/-- The inclusion `(𝔮, B) → (𝔤, B)` for coinduction. -/
def coinductionMap : Q.parabolicPair.RelativePairHom Q.intermediatePair where
  groupHom := MonoidHom.id _
  lieHom := Q.lie.incl
  map_kAlgebra _ hX := by
    obtain ⟨Y, hY, rfl⟩ := hX
    exact ⟨Y, hY, rfl⟩
  map_ad _ _ := rfl

/-- The inclusion `(𝔤, B) → (𝔤, K)` for the Zuckerman functor. -/
def zuckermanMap : Q.intermediatePair.RelativePairHom R.harishChandraPair where
  groupHom := Q.levi.compactInclusion
  lieHom := LieHom.id
  map_kAlgebra _ hX := by
    obtain ⟨Y, hY, rfl⟩ := hX
    exact Q.levi.map_kAlgebra Y hY
  map_ad _ _ := rfl

theorem coinductionMap_isGeometric : Q.coinductionMap.IsGeometric :=
  ⟨continuous_id, fun _ _ h => h⟩

theorem zuckermanMap_isGeometric : Q.zuckermanMap.IsGeometric :=
  ⟨Q.levi.continuous_compactInclusion, fun _ _ h => h⟩

/-- The nilradical as a subspace of the parabolic. -/
def nilradical : Submodule ℂ Q.lie := LinearMap.ker Q.projection.toLinearMap

/-- The nilradical embedded in the ambient complex Lie algebra. -/
def ambientNilradical : Submodule ℂ R.complexLieAlgebra :=
  Q.nilradical.map Q.lie.toSubmodule.subtype

/-- The part of the nilradical in the complex −1 eigenspace of θ. -/
def noncompactNilradical : Submodule ℂ R.complexLieAlgebra :=
  Q.ambientNilradical ⊓ LinearMap.ker (R.lieCartan.baseChange ℂ + LinearMap.id)

/-- The degree `S = dim_C(𝔲 ∩ 𝔨)` of the standard module construction. -/
def degree : ℕ := Module.finrank ℂ ↥(Q.ambientNilradical ⊓ R.kAlgebra.toSubmodule)

/-- The compact adjoint action preserves the kernel of the Levi projection. -/
theorem ad_mem_nilradical (k : Q.levi.group.maximalCompact) (X : Q.lie)
    (hX : X ∈ Q.nilradical) : Q.parabolicPair.ad k X ∈ Q.nilradical := by
  change Q.projection X = 0 at hX
  change Q.projection (Q.parabolicAdjoint k X) = 0
  have h : Q.parabolicAdjoint k X = ⟨R.complexAdjoint (k : R.complexLieNormalizer Q.lie) X,
      (k.1.2 (X : R.complexLieAlgebra)).mpr X.2⟩ :=
    Subtype.ext (pairAdjoint_eq_complexAdjoint (Q.levi.compactInclusion k) X)
  rw [h, Q.projectionAd, hX, map_zero]

/-- The kernel of the Levi projection is an ideal of the parabolic. -/
theorem lie_mem_nilradical (X Y : Q.lie) (hY : Y ∈ Q.nilradical) :
    ⁅X, Y⁆ ∈ Q.nilradical := by
  change Q.projection Y = 0 at hY
  change Q.projection ⁅X, Y⁆ = 0
  rw [LieHom.map_lie, hY, lie_zero]

/-- The degree-`S` induction of a Levi module, including the full nilradical determinant twist. -/
def IsStandardInduction (W : ModuleRep.{v, u, w} Q.levi.group.harishChandraPair)
    (X : ModuleRep.{v, u, w'} R.harishChandraPair) : Prop :=
  ∃ V : ModuleRep.{v, u, w} Q.parabolicPair,
    IsDeterminantTwist Q.projection Q.nilradical Q.ad_mem_nilradical Q.lie_mem_nilradical W V ∧
    IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap Q.degree V X

end VoganThetaParabolic

end Langlands.RealReductive
