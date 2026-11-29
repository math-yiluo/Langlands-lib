import Langlands.Global.AdelicRegularizedConeIntegralExtensionality
import Langlands.Global.AdelicWeylCentralPairing

/-! # Regularized pairings of finite linear combinations -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints

variable {F : Type} [Field F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (fam : StandardParabolicFamily F G)

local notation "Idx" => StandardIndex F G fam.i fam.ν

/-- The regularized integral of a finite sum of regular expansions is the sum of the
regularized integrals, whenever the expansion on the left has the stated pointwise evaluation. -/
theorem regularizedConeIntegral_eq_sum {Q : Idx} {κ : Type*} (s : Finset κ)
    (e : fam.UnitaryPairingExpansion Q) (v : κ → fam.UnitaryPairingExpansion Q) (c : κ → ℂ)
    (he : e.IsRegular) (hv : ∀ i ∈ s, (v i).IsRegular)
    (h : ∀ x, e.eval x = ∑ i ∈ s, c i * (v i).eval x) (T : V fam.T) :
    e.regularizedConeIntegral T = ∑ i ∈ s, c i * (v i).regularizedConeIntegral T := by
  let z (i : κ) := (v i).scale (c i)
  let t := s.sigma fun i => (z i).exponents
  have hUnit (u : fam.UnitaryPairingExpansion Q) (p) (hp : p ∈ u.exponents)
      (a : fam.relativeSimpleRoots Q) : (fam.corootValue Q p a).re = 0 := by
    simp [corootValue, complexParameterPairing_re, u.unitary p hp]
  have hh := sum_regularizedOrthantTerm_eq_of_eval_eq e.exponents t
    (fam.corootValue Q) (fun p => fam.corootValue Q p.2) e.coefficient
    (fun p => (z p.1).coefficient p.2)
    (hUnit e)
    (fun p hp => hUnit (z p.1) p.2 (Finset.mem_sigma.mp hp).2)
    he
    (fun p hp => hv p.1 (Finset.mem_sigma.mp hp).1 p.2 (Finset.mem_sigma.mp hp).2)
    (fun x => by
      change e.eval x = _
      rw [show t = s.sigma (fun i => (z i).exponents) from rfl, Finset.sum_sigma, h x]
      exact Finset.sum_congr rfl fun i _ => ((v i).eval_scale (c i) x).symm)
    (fam.weightCoordinate Q T)
  rw [show t = s.sigma (fun i => (z i).exponents) from rfl, Finset.sum_sigma] at hh
  change e.regularizedConeIntegral T = ∑ i ∈ s, (z i).regularizedConeIntegral T at hh
  simpa only [z, UnitaryPairingExpansion.regularizedConeIntegral_scale] using hh

/-- A finite combination of regular lower-rank pairings with common Haar weights
can be regularized term by term. The required comparison is on each normalized slice. -/
def RegularizedPairingFiniteLinearityStatement : Prop :=
  ∀ (vol : Idx → ℝ) {κ : Type} (s : Finset κ) (c : κ → ℂ)
    (e : ∀ Q : Idx, fam.UnitaryPairingExpansion Q)
    (v : κ → ∀ Q : Idx, fam.UnitaryPairingExpansion Q),
    (∀ Q, (e Q).IsRegular) → (∀ i ∈ s, ∀ Q, (v i Q).IsRegular) →
    (∀ Q x, (e Q).eval x = ∑ i ∈ s, c i * (v i Q).eval x) →
    ∀ T : V fam.T, fam.regularizedPairing vol e T =
      ∑ i ∈ s, c i * fam.regularizedPairing vol (v i) T

set_option maxHeartbeats 1600000 in
theorem regularizedPairingFiniteLinearity : fam.RegularizedPairingFiniteLinearityStatement := by
  classical
  intro vol κ s c e v he hv h T
  let : Finite Idx :=
    ((fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i fam.ν).finite_subsets.to_subtype)
  let : Fintype Idx := Fintype.ofFinite Idx
  simp only [regularizedPairing, finsum_eq_sum_of_fintype,
    fun Q => fam.regularizedConeIntegral_eq_sum s (e Q) (fun i => v i Q) c
      (he Q) (fun i hi => hv i hi Q) (h Q) T, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun Q _ => by ring

end Langlands.Global.StandardParabolicFamily
