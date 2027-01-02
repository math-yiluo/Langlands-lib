import Langlands.Endoscopy.SimultaneousTransfer.SingularIndicators
import Langlands.HarmonicAnalysis.SchwartzBruhatProduct

/-! # Twisted conjugation of source tests in the transfer domain -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme HarmonicAnalysis QuotientIntegration
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

section
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  {S : Type v} (B : TwistedSpace G S) (p : S) {H : Subgroup G} (le : H ≤ B.centralizer p)
  {dg : Measure G} (m : OrbitMeasure dg H) (ω : G →* ℂˣ) (f : S → ℂ) (g : G)

theorem orbital_pull_conj : orbital B p le m ω (fun x => f (B.conj g x)) =
    ((ω g)⁻¹ : ℂˣ).val * orbital B p le m ω f := by
  have he (q : LeftQuotient H) : weightedOrbit B p le ω (fun x => f (B.conj g x)) q =
      ((ω g)⁻¹ : ℂˣ).val * weightedOrbit B p le ω f (rightTranslate H g q) := by
    by_cases hω : H ≤ ω.ker
    · induction q using Quotient.inductionOn with
      | h x =>
        rw [rightTranslate_mk]
        simp only [weightedOrbit, dite_eq_left hω, descend_mk, B.conj_mul, map_mul]
        rw [← mul_assoc, ← Units.val_mul, mul_comm (ω g)⁻¹, mul_inv_cancel_right]
    · simp [weightedOrbit, hω]
  unfold orbital
  simp_rw [he]
  rw [integral_const_mul]
  exact congrArg _ (MeasurePreserving.integral_comp' (f := (rightTranslate H g).toMeasurableEquiv)
    (m.compat.right_invariant g) (weightedOrbit B p le ω f))

end

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (X : SourceSpace F)

namespace SourceSpace

/-- The right twisted action on source points. -/
def conjugation (g : rationalPoints X.G) : rationalPoints X.G ≃ₜ rationalPoints X.G where
  toFun := (rationalTwist X.α).conj g
  invFun := (rationalTwist X.α).conj g⁻¹
  left_inv := TwistedSpace.conj_inv_conj _ g
  right_inv p := by simpa only [inv_inv] using TwistedSpace.conj_inv_conj (rationalTwist X.α) g⁻¹ p
  continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
  continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const

/-- Pullback with no prefactor. The weight appears on the orbital class. -/
def pullConj (g : rationalPoints X.G) (f : SchwartzBruhat (rationalPoints X.G)) :
    SchwartzBruhat (rationalPoints X.G) :=
  SchwartzBruhat.compLeftInverse f (X.conjugation g) (X.conjugation g).symm
    (X.conjugation g).continuous (X.conjugation g).symm.continuous
    (X.conjugation g).symm_apply_apply

theorem classOf_pullConj (g : rationalPoints X.G) (f : SchwartzBruhat (rationalPoints X.G)) :
    X.tests.classOf (X.pullConj g f) = ((X.D.ω g)⁻¹ : ℂˣ).val • X.tests.classOf f := by
  rw [← map_smul, X.tests.classOf_eq_iff]
  intro p
  rw [map_smul, smul_eq_mul]
  change sqrtDiscriminant X.α p.val * orbital (rationalTwist X.α) p.val (X.D.le p)
    (X.D.neutral p) X.D.ω (fun x => f ((rationalTwist X.α).conj g x)) =
      _ * (sqrtDiscriminant X.α p.val * orbital (rationalTwist X.α) p.val (X.D.le p)
        (X.D.neutral p) X.D.ω f)
  rw [orbital_pull_conj, mul_left_comm]

end SourceSpace

variable {X} {Y : StableSpace F} (A : LocalMatching X Y)

theorem LocalMatching.solvable_pullConj (g : rationalPoints X.G)
    {f : SchwartzBruhat (rationalPoints X.G)} (hf : f ∈ A.solvableTests) :
    X.pullConj g f ∈ A.solvableTests := by
  obtain ⟨y, hy⟩ := hf
  refine ⟨((X.D.ω g)⁻¹ : ℂˣ).val • y, ?_⟩
  rw [X.classOf_pullConj]
  exact hy.smul _

end Langlands.Endoscopy.SimultaneousTransfer
