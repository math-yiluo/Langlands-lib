import Langlands.Representation.RealReductive.CayleyWallFiberComparison
import Langlands.Representation.RealReductive.CayleyWallTensorPhase
import Langlands.Representation.RealReductive.BlattnerModelCoverKernel

/-! # Triviality of the coroot sign on the zero split weight -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped Classical Langlands.RealReductive TensorProduct
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
open private exists_intertwiner_commuting from Langlands.Representation.RealReductive.CayleyWallTensorPhase
universe u v w i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

theorem GKModule.HasCompactScalar.translation_of_trivial
    {X : GKModule.{u,v,w} R} {F : GKModule.{u,v,i} R} {c : R.maximalCompact} {a : ℂ}
    (hX : X.HasCompactScalar c a) (hF : F.HasCompactScalar c 1)
    (χ : R.envelopingCenter → ℂ) (hR : R.IsInnerType) :
    (X.translation F χ hR).HasCompactScalar c a := by
  have h (v : X.Space ⊗[ℂ] F.Space) :
      tensorKRepresentation X.compactAction F.compactAction c v = a • v := by
    induction v using TensorProduct.inductionOn with
    | tmul x y => rw [tensorKRepresentation_tmul, hX, hF, one_smul, TensorProduct.smul_tmul']
    | add x y hx hy => rw [map_add, hx, hy, smul_add]
  exact fun v => Subtype.ext (h v.val)

namespace RealReductiveGroup.RealCartanRootTriple
open private adjoint_corootSign_sum from Langlands.Representation.RealReductive.CayleyLeviCenter
attribute [local instance] connectedComponentNormal wallLeviExtension_normal
variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (C : R.RealCartanRootTriple h α)
local notation "H₀" => (C.coroot : R.lieAlgebra)
local notation "Xrot" => ((Real.pi / 2 : ℂ) • C.rotationGenerator)

/-- The compact half-period viewed in the ambient maximal compact. -/
def compactCorootSign : R.maximalCompact :=
  ⟨C.corootSign, R.maximalCompact.pow_mem C.reflectionRepresentative_mem_maximalCompact 2⟩

set_option maxHeartbeats 1200000 in
/-- In any finite-dimensional module the half-period fixes vectors killed by
the split coroot. The quarter turn sends them to vectors killed by the compact
direction, while commuting with the half-period. -/
theorem compactCorootSign_fixes (X : GKModule.{u,v,w} R) [FiniteDimensional ℂ X.Space]
    {v : X.Space} (hv : X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] H₀) v = 0) :
    X.compactAction C.compactCorootSign v = v := by
  have hfix : R.harishChandraPair.ad C.compactCorootSign Xrot = Xrot := by
    rw [R.harishChandraPair_ad, map_smul, rotationGenerator, R.pairAdjoint_tmul]
    change (Real.pi / 2 : ℂ) • ((Complex.I / 2) ⊗ₜ[ℝ]
      R.adjoint C.corootSign (C.positive + R.daggerLie C.positive)) = _
    rw [adjoint_corootSign_sum C]
  have hc : X.compactAction C.compactCorootSign * X.lieAction Xrot =
      X.lieAction Xrot * X.compactAction C.compactCorootSign := by
    apply LinearMap.ext
    intro x
    have hcov := X.compatible.2.2.2 C.compactCorootSign Xrot x
    rw [hfix] at hcov
    exact hcov
  obtain ⟨U,hU,hcU⟩ := exists_intertwiner_commuting X.lieAction Xrot _ hc
  have he : expAd R.complexLieAlgebra Xrot ((1 : ℂ) ⊗ₜ[ℝ] H₀) =
      (-Complex.I) ⊗ₜ[ℝ] C.compactDirection := by
    rw [C.expAd_quarterTurn_apply, C.coroot_value]
    norm_num
  have hu := hU ((1 : ℂ) ⊗ₜ[ℝ] H₀) v
  rw [hv, map_zero, he] at hu
  have hZ : Real.pi • C.compactDirection ∈ R.realKAlgebra :=
    R.realKAlgebra.smul_mem _ (R.mem_realKAlgebra.mpr (congrArg Subtype.val C.daggerLie_compactDirection))
  have hz : X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] (Real.pi • C.compactDirection)) (U v) = (0 : ℂ) • U v := by
    have hmul : (1 : ℂ) ⊗ₜ[ℝ] (Real.pi • C.compactDirection) =
        ((Real.pi : ℂ) * Complex.I) • ((-Complex.I) ⊗ₜ[ℝ] C.compactDirection) := by
      rw [← TensorProduct.smul_tmul, Complex.real_smul, mul_one, TensorProduct.smul_tmul',
        smul_eq_mul, mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, mul_one]
    rw [hmul, map_smul, LinearMap.smul_apply, hu, smul_zero, zero_smul]
  apply U.injective
  have hk : C.compactCorootSign = ⟨R.exp (Real.pi • C.compactDirection),
      R.exp_mem_maximalCompact hZ⟩ := Subtype.ext C.corootSign_eq_exp
  rw [← hcU, hk, IsCompactCartanCover.compactAction_exp_of_eigen X hZ hz, Complex.exp_zero, one_smul]

variable (hh : R.IsThetaStableCartan h) (ht : R.IsCompactCartan (C.inverseCayleyCartan hh.1))
  (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
local notation "T" => C.inverseCayleyCartan (And.left hh)
local notation "M" => Q.zeroLeviSubgroup
local notation "U" => C.wallLeviExtension hh ht Q hQ
local notation "c" => C.compactWallLeviSign hh ht Q hQ

set_option maxHeartbeats 1200000 in
theorem splitWeightFactor_zero_sign (F : HilbertRepresentation.{v,max u v w} G)
    [FiniteDimensional ℂ F.Space] : (Q.splitWeightFactor F 0).HasCompactScalar c 1 := by
  let X := hilbertGKModule R F
  let : FiniteDimensional ℂ X.Space := (R.finiteDimensionalHarishChandraEquiv F).symm.finiteDimensional
  let Z : Q.splitPart := ⟨(H₀ : A), by
    rw [C.splitPart_eq_corootSpan_of_compact hh ht Q hQ]
    exact Submodule.subset_span (Set.mem_singleton _)⟩
  intro x
  rw [one_smul]
  have hx := (Q.mem_splitWeightSpace (Q.realParabolicTensorFactor X.toPairModule)
    (μ := 0) (x := x.val)).mp x.property Z
  rw [show (0 : Q.ComplexDual) Z = 0 from rfl, zero_smul] at hx
  exact Subtype.ext (C.compactCorootSign_fixes X (v := x.val) hx)

end RealReductiveGroup.RealCartanRootTriple

namespace RealReductiveGroup

/-- The value on the compact coroot half-period is unchanged by translation
parallel to the wall. -/
theorem wallResidualSign_add_of_zero {t : LieSubalgebra ℝ R.lieAlgebra}
    (S : Finset (t →ₗ[ℝ] ℂ)) (β lam ξ : t →ₗ[ℝ] ℂ)
    (hz : ξ (R.compactCartanCorootGenerator β) = 0) :
    wallResidualSign S β (lam + ξ) = wallResidualSign S β lam := by
  simp only [wallResidualSign, wallResidualWeight, LinearMap.add_apply, LinearMap.sub_apply,
    map_smul, hz, add_zero]

theorem wallResidualSign_simpleWallShift [ConnectedSpace G] {t : LieSubalgebra ℝ R.lieAlgebra}
    {Δ : Set (t →ₗ[ℝ] ℂ)} {β : t →ₗ[ℝ] ℂ} (ht : R.IsCompactCartan t)
    (hΔ : R.IsPositiveSystem t Δ) (hs : IsSimpleRoot Δ β) (S : Finset (t →ₗ[ℝ] ℂ))
    (lam : t →ₗ[ℝ] ℂ) :
    wallResidualSign S β (lam + simpleWallShift Δ β) = wallResidualSign S β lam := by
  apply wallResidualSign_add_of_zero
  apply Complex.ext
  · exact R.re_eq_zero_of_isAnalyticallyIntegral ht (isAnalyticallyIntegral_simpleWallShift ht hΔ hs) _
  · rw [← R.compactCartanCorootEvaluation_eq_im_generator, R.compactCartanCorootEvaluation_apply,
      rootPairing_simpleWallShift_self ht hΔ hs, mul_zero, Complex.zero_im]

namespace RealCartanRootTriple
attribute [local instance] connectedComponentNormal wallLeviExtension_normal
variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (C : R.RealCartanRootTriple h α) (hh : R.IsThetaStableCartan h)
  (ht : R.IsCompactCartan (C.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  [MeasurableSpace G] [BorelSpace G] {m : Measure Q.zeroLevi.zeroGroup}
  {S : Finset (C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ)} {β lam : C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ}
  {Δ : Set (C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ)}
local notation "T" => C.inverseCayleyCartan (And.left hh)
local notation "M" => Q.zeroLeviSubgroup
local notation "U" => C.wallLeviExtension hh ht Q hQ
local notation "c" => C.compactWallLeviSign hh ht Q hQ
local notation "H" => Subgroup.connectedComponentOfOne M
local notation "D" => Q.zeroLevi.identityComponent
local notation "t₁" => Q.zeroLevi.identityComponentCartanSubalgebra (Q.zeroLeviCartan zeroLeviLieAlgebra h)
local notation "L" => C.wallLeviConnectedParameter hh Q hQ
local notation "ν" => Q.zeroLevi.componentSliceMeasure Q.zeroLevi_zeroGroup_eq_top m
local notation "μ" => simpleWallShift Δ β

omit [BorelSpace G] in
set_option maxHeartbeats 1600000 in
/-- Translation by the zero split weight preserves the residual scalar. -/
theorem wallCoefficientBlock_sign [Fintype (M ⧸ U)] [ConnectedSpace G]
    (hΔ : R.IsPositiveSystem T Δ) (hs : IsSimpleRoot Δ β)
    (F : HilbertRepresentation.{v,max u v w} G) [FiniteDimensional ℂ F.Space]
    {δ : HilbertRepresentation.{v,max u v w} M} (hM : Q.zeroLevi.IsInnerType)
    (hw : C.IsWallLeviSeries hh ht Q hQ m S β (lam + μ) δ)
    (ha : IsAdmissibleLC δ.action Q.zeroLevi.maximalCompact) :
    (C.wallCoefficientBlock hh Q hQ lam F δ hM).HasCompactScalar c (wallResidualSign S β lam) := by
  have hsign := (C.exists_wallLeviSeries_fiber hh ht Q hQ ha hw).1
  rw [wallResidualSign_simpleWallShift ht hΔ hs] at hsign
  exact hsign.translation_of_trivial (C.splitWeightFactor_zero_sign hh ht Q hQ F)
    (C.wallLeviParameterCharacter hh Q hQ lam) hM

attribute [local irreducible] wallCoefficientBlock connectedWallCoefficientBlock
set_option maxHeartbeats 2000000 in
/-- For the simple wall shift, comparison of two discrete wall series reduces
entirely to the translation on the connected zero Levi. -/
theorem isWallCoefficientTranslation_simpleWallShift [Fintype (M ⧸ U)] [ConnectedSpace G]
    (hΔ : R.IsPositiveSystem T Δ) (hs : IsSimpleRoot Δ β)
    (F : HilbertRepresentation.{v,max u v w} G) [FiniteDimensional ℂ F.Space]
    {δ τ : HilbertRepresentation.{v,max u v w} M} (hM : Q.zeroLevi.IsInnerType)
    (hw : C.IsWallLeviSeries hh ht Q hQ m S β (lam + μ) δ)
    (hw' : C.IsWallLeviSeries hh ht Q hQ m S β lam τ)
    (hδ : Q.zeroLevi.IsIrreducibleDiscreteSeries δ) (hτ : Q.zeroLevi.IsIrreducibleDiscreteSeries τ)
    (hcomp : ∀ σ σ' : HilbertRepresentation.{v,max u v w} H,
      (D).IsDiscreteSeriesOfParameter t₁ (L (lam + μ)) ν σ →
      (D).IsDiscreteSeriesOfParameter t₁ (L lam) ν σ' →
      (C.connectedWallCoefficientBlock hh Q hQ lam F σ hM).IsEquivalent (hilbertGKModule (D) σ')) :
    C.IsWallCoefficientTranslation hh Q hQ lam μ F δ τ hM := by
  exact C.isWallCoefficientTranslation_of_connected hh ht Q hQ (lam := lam) (ξ := μ) F hM hw hw' hδ hτ
    (C.wallCoefficientBlock_sign hh ht Q hQ (lam := lam) hΔ hs F hM hw hδ.2.1) hcomp

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
