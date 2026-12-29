import Langlands.Endoscopy.EllipticSL2.RealProductTorusExpansion
import Langlands.Endoscopy.EllipticSL2.RealProductQuadraticConorm

/-! # Matching independent finite sums on regular rational rows -/

noncomputable section
open scoped QuadraticAlgebra MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global
open Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
open Cone
set_option autoImplicit false
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

variable {K : Type} [Field K] [NumberField K] {I J H : Type*}
  (r : I ↪ RealPlace K) {d : K} {S : Finset (FinitePlace K)} {W : Set (Coordinates S)}
  [Fintype I] [∀ i, Fact (¬ IsSquare (radicands r d i))]
  (a t : I → ℝˣ) [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i)))

/-- Regular real orbital sums times the finite test at a rational point. -/
def groupRows (W : Set (Coordinates S)) (y : PureSource I S) (v : Row d W) : ℂ :=
  sample (finiteTest d W) y.2 v *
    regular μ dt (realLambda ∘ a) t (globalSamples r S d W) y.1 (index r v)

/-- The two combinations may have unrelated supports and coefficients. -/
def RegularAgreement (W : Set (Coordinates S)) (l : PureSource I S →₀ ℂ)
    (q : PureTorus r d S →₀ ℂ) : Prop :=
  Finsupp.linearCombination ℂ (groupRows r a t μ dt W) l =
    Finsupp.linearCombination ℂ (torusRows r d W) q

/-- Transfer only at the real places, keeping the finite test. -/
def torusPair (y : PureSource I S) : PureTorus r d S :=
  (transfer μ dt (realLambda ∘ a) t y.1, y.2)

theorem groupRows_eq :
    groupRows r a t μ dt W = torusRows r d W ∘ torusPair r a t μ dt := by
  funext y v
  apply congrArg (sample (finiteTest d W) y.2 v * ·)
  exact Finset.prod_congr rfl fun i _ =>
    (testTransfer_regular (μ i) (dt i) _ _ _ (realPart_regular r v i)).symm

variable (l : PureSource I S →₀ ℂ) (q : PureTorus r d S →₀ ℂ)

theorem regularAgreement_mapDomain :
    RegularAgreement r a t μ dt W l (l.mapDomain (torusPair r a t μ dt)) := by
  rw [RegularAgreement, Finsupp.linearCombination_mapDomain, groupRows_eq]

variable [Fintype H] {z : J → Points (radicands r d)} (π : H → J)
  (c : H → LocalRow d W →₀ ℂ) (b : Row d W →₀ ℂ)

section
variable [Nonempty I] [Fact (¬ IsSquare d)] (hW : IsOpen W)

include hW in
theorem torusExpansion_of_regularAgreement (h : RegularAgreement r a t μ dt W l q) :
    Finsupp.linearCombination ℂ (torusExpansion r c b (z := z) π) q =
      Finsupp.linearCombination ℂ (transferredExpansion r (z := z) π a t μ dt c b) l := by
  unfold RegularAgreement at h
  have he := (torusExpansion_interpolates r hW π c b (z := z)).finiteSums.eq
    (h.symm.trans (regularAgreement_mapDomain r a t μ dt l (W := W)))
  rw [Finsupp.linearCombination_mapDomain] at he
  exact he
end

variable [DecidableEq J]
  (hz : ∀ j i, (z j i).val.val.im = 0) (A : Measures hz)
  (p : J → (I → Bool) → LocalRow d W →₀ ℂ)

/-- At each finite point, add all contributions over a central tuple and
convert this mass to the signed orbit coefficients for the specified measures. -/
def CalibratedOrbits (p : J → (I → Bool) → LocalRow d W →₀ ℂ)
    (c : H → LocalRow d W →₀ ℂ) : Prop :=
  ∀ w, (fun j e => p j e w) = weights hz A (factors μ dt (realLambda ∘ a) t)
    (collect π fun k => c k w)

theorem calibratedOrbits_iff :
    CalibratedOrbits r a t μ dt π hz A p c ↔
      p = fun j e => weights hz A (factors μ dt (realLambda ∘ a) t) 1 j e • gather π 1 c j := by
  constructor
  · intro hp
    funext j e
    apply Finsupp.ext
    intro w
    have hw := congrFun (congrFun (hp w) j) e
    simp only [Finsupp.smul_apply, smul_eq_mul, gather_apply, weights, Pi.one_apply, mul_one,
      one_mul] at hw ⊢
    exact hw.trans (mul_comm _ _)
  · intro he w
    rw [he]
    funext j e
    simp only [Finsupp.smul_apply, smul_eq_mul, gather_apply, weights, Pi.one_apply, mul_one,
      one_mul]
    exact mul_comm _ _

theorem existsUnique_calibratedOrbits :
    ∃! q, CalibratedOrbits r a t μ dt π hz A q c := by
  simp_rw [calibratedOrbits_iff r a t μ dt π c hz A]
  exact ⟨_, rfl, fun _ h => h⟩

variable [DecidableEq I] [Fintype J] (hp : CalibratedOrbits r a t μ dt π hz A p c)

include hp in
theorem sourceExpansion_eq_transferred :
    sourceExpansion r hz A p a t b μ dt =
      transferredExpansion r (z := z) π a t μ dt c b := by
  have he := (calibratedOrbits_iff r a t μ dt π c hz A p).mp hp
  funext y
  rw [sourceExpansion, transferredExpansion, torusExpansion, distribution_collect π,
    transfer_distribution hz A]
  congr 1
  · exact congrArg (fun E => Finsupp.linearCombination ℂ E b)
      (congrFun (groupRows_eq r a t μ dt (W := W)) y)
  · refine congrArg (fun E => orbitalSum hz A E y.1) ?_
    funext j e
    rw [he, finiteDistribution_smul, finiteDistribution_gather]
    simp only [weights, Pi.one_apply, mul_one, one_mul]
    exact mul_comm _ _

variable [Nonempty I] [Fact (¬ IsSquare d)] (hW : IsOpen W)

include hW hp in
theorem regularAgreement_iff_expansions :
    RegularAgreement r a t μ dt W l q ↔
      ∀ b : Row d W →₀ ℂ, Finsupp.linearCombination ℂ (sourceExpansion r hz A p a t b μ dt) l =
        Finsupp.linearCombination ℂ (torusExpansion r c b (z := z) π) q := by
  constructor
  · intro h b
    rw [sourceExpansion_eq_transferred r a t μ dt π c b hz A p hp,
      torusExpansion_of_regularAgreement r a t μ dt l q π c b hW h]
  · intro h
    unfold RegularAgreement
    funext v
    have h1 := h (Finsupp.single v 1)
    have h0 := h 0
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply] at h1 h0
    simp only [sourceExpansion, torusExpansion, Finsupp.linearCombination_single, map_zero,
      one_smul, zero_add] at h1 h0
    simp only [Finsupp.sum, smul_add, Finset.sum_add_distrib]
      at h1 h0
    rw [h0] at h1
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply]
    exact add_right_cancel h1

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
