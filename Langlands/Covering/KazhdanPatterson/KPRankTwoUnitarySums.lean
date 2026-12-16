import Langlands.Covering.KazhdanPatterson.KPRankTwoMinimalContinuation
import Langlands.Global.AdelicEisensteinFamilyLinearity

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported ENNReal NNReal InnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic
  Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Aubert.General.RepresentedParabolic
open Filter Langlands.GroupScheme.RealTorusSpace
open scoped _root_.Topology
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
local notation "H" => AdelicGroupPoints F G
open scoped Classical

/-- Continuous rationally invariant functions with purely imaginary normalized
exponents in every standard constant term. -/
def UnitaryFunction (fam : StandardParabolicFamily F G) (φ : H → ℂ) : Prop :=
  Continuous φ ∧ IsLeftInvariantUnder F G (rationalSubgroup F G) φ ∧ UnitaryTerms fam φ

variable {fam : StandardParabolicFamily F G}

theorem UnitaryFunction.right {φ : H → ℂ} (h : UnitaryFunction fam φ) (z : H) :
    UnitaryFunction fam (fun g => φ (g * z)) := by
  refine ⟨h.1.comp (continuous_id.mul continuous_const), ?_, ?_⟩
  · intro y hy g
    exact (congrArg φ (mul_assoc y g z)).trans (h.2.1 y hy (g * z))
  intro S
  obtain ⟨k, lam, v, hl, hv, he⟩ := h.2.2 S
  refine ⟨k, lam, fun j g => v j (g * z), hl, ?_, ?_⟩
  · intro j
    obtain ⟨n, hn⟩ := hv j
    refine ⟨n, fun g => ?_⟩
    simpa only [StandardParabolicFamily.normalizedAction, mul_assoc] using hn (g * z)
  · funext g
    have he' := congrFun he (g * z)
    unfold StandardParabolicFamily.constantTerm subgroupConstantTerm at he' ⊢
    simpa only [mul_assoc, Finset.sum_apply] using he'

theorem UnitaryFunction.sum {m : ℕ} (a : Fin m → ℂ) {f : Fin m → H → ℂ}
    (h : ∀ i, UnitaryFunction fam (f i)) :
    UnitaryFunction fam (fun g => ∑ i, a i * f i g) := by
  refine ⟨continuous_finsetSum _ (fun i _ => continuous_const.mul (h i).1), ?_, ?_⟩
  · intro y hy g
    exact Finset.sum_congr rfl fun i _ => congrArg (a i * ·) ((h i).2.1 y hy g)
  intro S
  choose k lam v hl hv he using fun i => (h i).2.2 S
  let e : Fin (∑ i, k i) ≃ (Σ i, Fin (k i)) := finSigmaFinEquiv.symm
  let w (p : Σ i, Fin (k i)) (g : H) := a p.1 * v p.1 p.2 g
  refine ⟨_, fun j => lam (e j).1 (e j).2, fun j => w (e j),
    fun j => hl (e j).1 (e j).2, ?_, ?_⟩
  · intro j
    apply (fam.hasExponent_iff _ _ _).mpr
    obtain ⟨n, hn⟩ := (fam.hasExponent_iff _ _ _).mp (hv (e j).1 (e j).2)
    exact ⟨n, fam.hasPolynomialOrbit_const_mul S hn (a (e j).1)⟩
  · rw [fam.constantTerm_finset_sum S Finset.univ a f (fun i _ =>
      fam.integrable_constantTermIntegrand_of_rationalInvariant S (h i).1 (h i).2.1),
      e.sum_comp w, Fintype.sum_sigma]
    funext g
    simp only [he, Finset.sum_apply, Finset.mul_sum, w]

end Langlands.KazhdanPatterson.RankTwoMoments
