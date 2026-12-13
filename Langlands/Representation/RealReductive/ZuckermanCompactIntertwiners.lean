import Langlands.Representation.RealReductive.ZuckermanMultiplicity
import Langlands.Representation.Archimedean.BGChaseReps

/-! # Compact intertwiners into the Zuckerman module -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {V : Type w} [AddCommGroup V] [Module ℂ V]
  (ρ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
  (E : ModuleRep.{v, u, u} R.compactPair) [FiniteDimensional ℂ E.Space]

/-- The compact Lie algebra acts on linear maps by the difference of the two actions. -/
abbrev homAction := BGChase.homLie E.lieAction (ρ.comp R.kAlgebra.incl)

/-- Matrix coefficients realize the space of compact intertwiners into the
representative functions. -/
def coefficientData : MultiplicityData (diagonal ρ) (rightAction R V) E.groupAction
    (homAction ρ E) where
  commute := diagonal_rightAction ρ
  eval := {
    toFun e := {
      toFun p := coeff E p e
      map_add' _ _ := functions_ext fun _ => rfl
      map_smul' _ _ := functions_ext fun _ => rfl }
    map_add' e e' := LinearMap.ext fun p => map_add (coeff E p) e e'
    map_smul' c e := LinearMap.ext fun p => map_smul (coeff E p) c e }
  group k e p := (rightAction_coeff k E p e).symm
  lie X e p := by
    change diagonal ρ X (coeff E p e) = coeff E (homAction ρ E X p) e
    apply functions_ext
    intro k
    simp [leftLie_coeff, homAction, BGChase.homLie_apply]
    abel
  separate := by
    intro p p' h
    apply LinearMap.ext
    intro e
    have he : coeff E p e = coeff E p' e := h e
    simpa using congrArg (fun f : functions R V => f.val 1) he
  realize := by
    intro f hf
    let p : E.Space →ₗ[ℂ] V := {
      toFun e := (f e).val 1
      map_add' e e' := by simp
      map_smul' c e := by simp }
    refine ⟨p, fun e => functions_ext fun k => ?_⟩
    change (f (E.groupAction k e)).val 1 = (f e).val k
    rw [hf, rightAction_apply, one_mul]

variable (t : LieSubalgebra ℂ R.kAlgebra) (q : ℕ)

/-- Compact intertwiners into the Zuckerman module in terms of relative cohomology
with linear-map coefficients. -/
def compactIntertwinerEquiv : relativeLieAlgebraCohomology (homAction ρ E) t q ≃ₗ[ℂ]
    E.groupAction.IntertwiningMap (groupAction ρ t q) := by
  let : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  exact (coefficientData ρ E).equiv t q (rightModule R V).isGKModule

@[simp] theorem compactIntertwinerEquiv_mk_apply
    (z : relativeCocycles (homAction ρ E) t q) :
    compactIntertwinerEquiv ρ E t q (Submodule.Quotient.mk z) =
      (coefficientData ρ E).toIntertwiner t q z := rfl

@[simp] theorem coefficientData_family_apply (z : relativeCocycles (homAction ρ E) t q)
    (e : E.Space) (x : Fin q → R.kAlgebra) (k : R.maximalCompact) :
    (((coefficientData ρ E).family t q z e).val x).val k = z.val x (E.groupAction k e) := rfl

end Langlands.RealReductive.Zuckerman
