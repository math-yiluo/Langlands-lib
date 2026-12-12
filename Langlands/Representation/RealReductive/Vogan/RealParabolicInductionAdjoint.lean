import Langlands.Representation.RealReductive.Vogan.RealParabolicCoefficient
import Langlands.Representation.RealReductive.NormalizedInductionSmoothComparisonProof
import Langlands.Representation.RealReductive.NormalizedInductionOfAdmissible

/-!
# The degree-zero adjunction for a real parabolic

Evaluation at one on normalized induction is the counit for the
inclusion of the real parabolic pair, with the inducing coefficient
shifted by `ρ`.
-/

open MeasureTheory Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open scoped TensorProduct

noncomputable section

set_option maxHeartbeats 6000000

namespace Langlands.RealReductive.ParabolicPair

open private compactFrobeniusFunction inductionModule
  from Langlands.Representation.RealReductive.LanglandsClassification.ParabolicFrobenius

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (σ : HilbertRepresentation.{v, max v w} P.zeroLeviSubgroup) (ν : P.ComplexDual)

local notation "hz" => Langlands.RealReductive.zeroLeviLieAlgebra

private abbrev inductionFrechet := (P.normalizedInduction σ ν).toFrechet

private abbrev moduleOfFrechet (D : RealReductiveGroup 𝔸 G) (π : FrechetRepresentation.{v, w} G) :
    ModuleRep.{v, u, w} D.harishChandraPair where
  Space := harishChandraSpace D π
  groupAction := harishChandraKAction D π
  lieAction := harishChandraLieAction D π
  isGKModule := (isHarishChandraModuleOf_harishChandra D π).2.2

private abbrev pairOfGKModule {D : RealReductiveGroup 𝔸 G} (X : GKModule.{u, v, w} D) :
    ModuleRep.{v, u, w} D.harishChandraPair where
  Space := X.Space
  groupAction := X.compactAction
  lieAction := X.lieAction
  isGKModule := X.compatible

/-- The inducing Harish-Chandra module with its actual group and Lie actions. -/
abbrev realParabolicInducingHC : ModuleRep.{v, u, max v w} P.zeroLevi.harishChandraPair :=
  moduleOfFrechet P.zeroLevi σ.toFrechet

/-- The Harish-Chandra module of normalized induction. -/
abbrev realParabolicInducedHC : ModuleRep.{v, u, max v w} R.harishChandraPair :=
  pairOfGKModule (inductionModule P σ ν)

local notation "W" => P.realParabolicInducingHC σ
local notation "V" => P.realParabolicInducedHC σ ν
local notation "Wₚ" => P.realParabolicCoefficient W ν
local notation "IndHC" => harishChandraSpace R (inductionFrechet P σ ν)
local notation "MHC" => harishChandraSpace P.zeroLevi σ.toFrechet
local notation "dV" => harishChandraLieAction R (inductionFrechet P σ ν)

section Counit

variable (represent : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet →ₗ[ℂ]
    P.normalizedInductionSmooth σ ν)
  (hK : ∀ (k : R.maximalCompact) (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet),
    represent (harishChandraKAction R (P.normalizedInduction σ ν).toFrechet k a) =
      P.normalizedInductionTranslation σ ν (k : G) (represent a))
  (hD : ∀ (X : R.lieAlgebra) (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) (g : G),
    HasDerivAt (fun t : ℝ => (represent a).val ((R.exp (t • X))⁻¹ * g))
      ((represent (harishChandraLieOperator R (P.normalizedInduction σ ν).toFrechet X a)).val g) 0)

include represent hK hD

private theorem inducedEvaluation_realParabolicLie (X : P.complexParabolicLie) (x : IndHC) :
    let c := inducedEvaluation (P := P) (σ := σ) (ν := ν) represent hK hD hz
    c (dV (X : R.complexLieAlgebra) x) = P.realParabolicCoefficientLie W ν X (c x) := by
  intro c
  let A : P.complexParabolicLie →ₗ[ℂ] MHC :=
    { toFun := fun Y => c (dV (Y : R.complexLieAlgebra) x)
      map_add' Y Z := by
        change c (dV ((Y : R.complexLieAlgebra) + Z.val) x) = _
        rw [map_add, LinearMap.add_apply, map_add]
      map_smul' t Y := by
        change c (dV (t • (Y : R.complexLieAlgebra)) x) = _
        rw [map_smul, LinearMap.smul_apply, map_smul]
        rfl }
  let B : P.complexParabolicLie →ₗ[ℂ] MHC :=
    (LinearMap.applyₗ (R := ℂ) (c x)).comp (P.realParabolicCoefficientLie W ν).toLinearMap
  have hLie (Y : R.lieAlgebra) :
      dV ((1 : ℂ) ⊗ₜ[ℝ] Y) x = harishChandraLieOperator R (inductionFrechet P σ ν) Y x := by
    rw [harishChandraLieAction_tmul, one_smul]
  suffices h : X ∈ LinearMap.ker (A - B) from sub_eq_zero.mp (LinearMap.mem_ker.mp h)
  refine P.complexParabolicLie_le_of_directions (LinearMap.ker (A - B)) ?_ ?_ ?_ X
  · intro Y
    apply LinearMap.mem_ker.mpr
    apply sub_eq_zero.mpr
    change c (dV (P.complexParabolicZeroLeviInclusion (1 ⊗ₜ[ℝ] Y)).val x) =
      P.realParabolicCoefficientLie W ν (P.complexParabolicZeroLeviInclusion (1 ⊗ₜ[ℝ] Y)) (c x)
    rw [coe_complexParabolicZeroLeviInclusion_tmul, P.realParabolicCoefficientLie_zeroLevi, hLie]
    exact inducedEvaluation_lie_tmul (P := P) (σ := σ) (ν := ν) represent hK hD hz
      (isHarishChandraModuleOf_harishChandra P.zeroLevi σ.toFrechet) Y x
  · intro H
    apply LinearMap.mem_ker.mpr
    apply sub_eq_zero.mpr
    change c (dV (P.realParabolicSplitVector H).val x) =
      P.realParabolicCoefficientLie W ν (P.realParabolicSplitVector H) (c x)
    rw [coe_realParabolicSplitVector, P.realParabolicCoefficientLie_split, hLie]
    exact Subtype.ext (inducedEvaluationRaw_split (P := P) (σ := σ) (ν := ν) represent hD H x)
  · intro Y hY
    apply LinearMap.mem_ker.mpr
    apply sub_eq_zero.mpr
    change c (dV (P.realParabolicNilVector Y hY).val x) =
      P.realParabolicCoefficientLie W ν (P.realParabolicNilVector Y hY) (c x)
    rw [coe_realParabolicNilVector, P.realParabolicCoefficientLie_nil, hLie]
    exact Subtype.ext (inducedEvaluationRaw_nil (P := P) (σ := σ) (ν := ν) represent hD hY x)

private theorem inducedEvaluation_eq_of_compactPicture
    (hEmbed : ∀ a : IndHC, P.normalizedInductionEmbed σ ν (represent a) =
      (a : (inductionFrechet P σ ν).Space))
    (X : GKModule.{u, v, max v w} R) (S : X.Space →ₗ[ℂ] MHC)
    (x : X.Space) (y : IndHC)
    (hAE : ⇑(y.val.val : Lp σ.Space 2 R.maximalCompactHaar) =ᵐ[R.maximalCompactHaar]
      fun k => (S (X.compactAction k⁻¹ x)).val) :
    let c := inducedEvaluation (P := P) (σ := σ) (ν := ν) represent hK hD hz
    c y = S x := by
  intro c
  let s := (harishChandraSpace P.zeroLevi σ.toFrechet).subtype.comp S
  let ψ := compactFrobeniusFunction P σ X s x
  have hRestrict := P.coeFn_normalizedInductionRestrict σ ν (represent y)
  have hLp : P.normalizedInductionRestrict σ ν (represent y) =
      (y.val.val : Lp σ.Space 2 R.maximalCompactHaar) :=
    congrArg (fun a : (inductionFrechet P σ ν).Space => a.val) (hEmbed y)
  rw [hLp] at hRestrict
  have hCont : Continuous (fun k : R.maximalCompact => (S (X.compactAction k⁻¹ x)).val) :=
    ψ.continuous
  have hEq : (fun k : R.maximalCompact => (represent y).val (k : G)) =
      (fun k => (S (X.compactAction k⁻¹ x)).val) :=
    Measure.eq_of_ae_eq (hRestrict.symm.trans hAE)
      ((P.continuous_of_mem_normalizedInductionSmooth (represent y).prop).comp continuous_subtype_val)
      hCont
  have hOne := congrArg (fun f : R.maximalCompact → σ.Space => f 1) hEq
  exact Subtype.ext (by
    change (represent y).val 1 = (S x).val
    simpa only [Subgroup.coe_one, inv_one, map_one, Module.End.one_apply] using hOne)

end Counit

private theorem unique_of_evaluation_separates {K L E : Type*} [Group K] [TopologicalSpace K]
    [LieRing L] [LieAlgebra ℂ L] [AddCommGroup E] [Module ℂ E] {Q : HarishChandraPair K L}
    {T U : ModuleRep Q} (c : U.Space →ₗ[ℂ] E)
    (hSep : ∀ y, (∀ k, c (U.groupAction k y) = 0) → y = 0)
    {f g : T.Space →ₗ[ℂ] U.Space} (hf : T.Intertwines U f) (hg : T.Intertwines U g)
    (h : c.comp f = c.comp g) : f = g := by
  apply LinearMap.ext
  intro x
  apply sub_eq_zero.mp
  refine hSep (f x - g x) fun k => ?_
  have hfK : f (T.groupAction k x) = U.groupAction k (f x) := hf.1 k x
  have hgK : g (T.groupAction k x) = U.groupAction k (g x) := hg.1 k x
  rw [map_sub, map_sub, ← hfK, ← hgK, sub_eq_zero]
  exact LinearMap.congr_fun h (T.groupAction k x)

/-- For an admissible inducing representation, normalized induction
represents the right adjoint of restriction to the real parabolic pair
at the normalized parabolic coefficient. -/
def RealParabolicInductionAdjointStatement : Prop :=
  IsAdmissibleLC σ.action P.zeroLevi.maximalCompact →
    ∃ c : IndHC →ₗ[ℂ] MHC,
      ModuleRep.IsRightAdjointValue P.realParabolicPairInclusion Wₚ V c

theorem realParabolicInductionAdjoint : P.RealParabolicInductionAdjointStatement σ ν := by
  intro hσ
  have hSmooth : NormalizedInductionSmoothComparisonStatement.{u, v, max v w} :=
    normalizedInductionSmoothComparison
  have hAdm : IsAdmissibleLC (inductionFrechet P σ ν).action R.maximalCompact :=
    normalizedInductionOfAdmissible P σ ν hσ
  obtain ⟨represent, hEmbed, hK, hD⟩ := hSmooth 𝔸 G R P σ ν
  let c := inducedEvaluation (P := P) (σ := σ) (ν := ν) represent hK hD hz
  refine ⟨c, P.realParabolicZuckermanMap_isGeometric.comp P.realParabolicCoinductionMap_isGeometric,
    ?_, P.inducedEvaluation_realParabolicLie σ ν represent hK hD, ?_⟩
  · intro k x
    exact Subtype.ext (inducedEvaluationRaw_K (P := P) (σ := σ) (ν := ν) represent hK k x)
  · intro T f hfK hfLie
    let X : GKModule.{u, v, max v w} R :=
      { Space := T.Space
        compactAction := T.groupAction
        lieAction := T.lieAction
        compatible := T.isGKModule }
    have hfM (Y : P.zeroLevi.lieAlgebra) (x : X.Space) :
        f (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] P.zeroLeviLieMap hz Y) x) =
          (W).lieAction (1 ⊗ₜ[ℝ] Y) (f x) := by
      have h := hfLie (P.complexParabolicZeroLeviInclusion (1 ⊗ₜ[ℝ] Y)) x
      change f (X.lieAction (P.complexParabolicZeroLeviInclusion (1 ⊗ₜ[ℝ] Y)).val x) =
        P.realParabolicCoefficientLie W ν (P.complexParabolicZeroLeviInclusion (1 ⊗ₜ[ℝ] Y)) (f x) at h
      rwa [coe_complexParabolicZeroLeviInclusion_tmul, P.realParabolicCoefficientLie_zeroLevi] at h
    have hfA (H : P.splitPart) (x : X.Space) :
        f (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap H) x) =
          (ν H + (P.rho H : ℂ)) • f x := by
      have h := hfLie (P.realParabolicSplitVector H) x
      change f (X.lieAction (P.realParabolicSplitVector H).val x) =
        P.realParabolicCoefficientLie W ν (P.realParabolicSplitVector H) (f x) at h
      rwa [coe_realParabolicSplitVector, P.realParabolicCoefficientLie_split] at h
    have hfN (Y : R.lieAlgebra) (hY : (Y : 𝔸) ∈ P.nilradical) (x : X.Space) :
        f (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Y) x) = 0 := by
      have h := hfLie (P.realParabolicNilVector Y hY) x
      change f (X.lieAction (P.realParabolicNilVector Y hY).val x) =
        P.realParabolicCoefficientLie W ν (P.realParabolicNilVector Y hY) (f x) at h
      rwa [coe_realParabolicNilVector, P.realParabolicCoefficientLie_nil] at h
    obtain ⟨g₀, hg₀, _, hPicture⟩ := P.parabolicFrobenius σ ν X f hSmooth hAdm hfK hfM hfA hfN
    let g : T.Space →ₗ[ℂ] (V).Space := g₀
    have hg : T.Intertwines (V) g := hg₀
    have hCg : c.comp g = f := LinearMap.ext fun x =>
      P.inducedEvaluation_eq_of_compactPicture σ ν represent hK hD hEmbed X f x (g x) (hPicture x)
    refine ⟨g, ⟨hg, hCg⟩, ?_⟩
    rintro g' ⟨hg', hCg'⟩
    refine unique_of_evaluation_separates c ?_ hg' hg (hCg'.trans hCg.symm)
    intro y h
    apply eq_zero_of_inducedEvaluationRaw_K_eq_zero (P := P) (σ := σ) (ν := ν)
      represent hK hEmbed (a := y)
    intro k
    exact congrArg Subtype.val (h k)

#check RealParabolicInductionAdjointStatement

end Langlands.RealReductive.ParabolicPair
