import Langlands.Endoscopy.EllipticSL2.RealProductLiftedExpansion

/-! # Detection of finite distributions by real transfer -/

noncomputable section
open scoped QuadraticAlgebra MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
open Cone
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology
set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K] {I J H H' : Type*} (r : I ↪ RealPlace K)
  {d : K} {S : Finset (FinitePlace K)} {W : Set (Coordinates S)} [Fintype I]

/-- Equality on finite sums whose values are invariant under independent real inversions. -/
def AgreeOnImage (d : K) (W : Set (Coordinates S)) (L L' : PureTorus r d S → ℂ) : Prop :=
  ∀ q : PureTorus r d S →₀ ℂ, (∀ (w : LocalRow d W) (z : Points (radicands r d)) (e : I → Bool),
      torusValue r q w (invertAt e z) = torusValue r q w z) →
    Finsupp.linearCombination ℂ L q = Finsupp.linearCombination ℂ L' q

variable [Nonempty I] [∀ i, Fact (¬ IsSquare (radicands r d i))]
  [Fintype J] [DecidableEq J] [Fintype H] [Fintype H']
  (hW : IsOpen W) {z : J → Points (radicands r d)}
  (hz : ∀ j i, (z j i).val.val.im = 0) (hinj : Function.Injective z)
  (π : H → J) (c : H → LocalRow d W →₀ ℂ) (b : Row d W →₀ ℂ)
  (π' : H' → J) (c' : H' → LocalRow d W →₀ ℂ) (b' : Row d W →₀ ℂ)

section
variable (a t : I → ℝˣ) [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i))) [∀ i, (dt i).IsHaarMeasure]

include hW hz hinj in
theorem transferredExpansion_eq_iff :
    transferredExpansion r (z := z) π a t μ dt c b = transferredExpansion r (z := z) π' a t μ dt c' b' ↔
      b.mapDomain (traceRow r) = b'.mapDomain (traceRow r) ∧ gather π 1 c = gather π' 1 c' := by
  classical
  let A : Measures hz := fun j i e => JordanMeasure.normalized (re_sq (hz j i)) (sign_sq e)
  obtain ⟨p, hp, _⟩ := existsUnique_calibratedOrbits r a t μ dt π c hz A
  rw [← sourceExpansion_eq_transferred r a t μ dt π c b hz A p hp,
    sourceExpansion_eq_transferred_iff r a t μ dt hW hz A hinj π']
  refine and_congr_right fun _ => ?_
  constructor
  · intro hp'
    have hK (i : I) : factors μ dt (realLambda ∘ a) t i ≠ 0 :=
      real_factor_ne_zero (μ i) (dt i) (t i) (a i)
    funext j
    ext w
    simp only [gather_apply, Pi.one_apply, mul_one]
    exact congrFun (weights_injective hz A hK ((hp w).symm.trans (hp' w))) j
  · intro he
    rw [calibratedOrbits_iff r a t μ dt π' c' hz A, ← he]
    exact (calibratedOrbits_iff r a t μ dt π c hz A p).mp hp

omit [Fintype J] [DecidableEq J] in
include hW in
theorem agreeOnImage_iff_transferredExpansion [Fact (¬ IsSquare d)] :
    AgreeOnImage r d W (torusExpansion r c b (z := z) π) (torusExpansion r c' b' (z := z) π') ↔
    transferredExpansion r (z := z) π a t μ dt c b = transferredExpansion r (z := z) π' a t μ dt c' b' := by
  constructor
  · intro h
    funext y
    have he := h ((Finsupp.single y 1).mapDomain (torusPair r a t μ dt))
      (torusValue_transfer_inv r a t μ dt _)
    rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_mapDomain,
      Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul] at he
    exact he
  · intro h q hq
    obtain ⟨l,hl⟩ := (exists_regularAgreement_iff r a t μ dt hW q).mpr hq
    rw [torusExpansion_of_regularAgreement r a t μ dt l q π c b hW hl,
      torusExpansion_of_regularAgreement r a t μ dt l q π' c' b' hW hl, h]
end

variable [Fact (¬ IsSquare d)]

attribute [local instance] torus_isTopologicalGroup torus_t2 torus_compact sl2_locallyCompact

include hW hz hinj in
theorem agreeOnImage_iff :
    AgreeOnImage r d W (torusExpansion r c b (z := z) π) (torusExpansion r c' b' (z := z) π') ↔
      b.mapDomain (traceRow r) = b'.mapDomain (traceRow r) ∧ gather π 1 c = gather π' 1 c' := by
  let _ : MeasurableSpace (SL(2, ℝ)) := borel _
  let _ : BorelSpace (SL(2, ℝ)) := ⟨rfl⟩
  let _ : ∀ i, MeasurableSpace (Torus (radicands r d i)) := fun _ => borel _
  let _ : ∀ i, BorelSpace (Torus (radicands r d i)) := fun _ => ⟨rfl⟩
  let μ : I → Measure (SL(2, ℝ)) := fun _ => Measure.haar
  let dt : ∀ i, Measure (Torus (radicands r d i)) := fun _ => Measure.haar
  let _ : ∀ i, (μ i).IsHaarMeasure := fun _ => by unfold μ; infer_instance
  let _ : ∀ i, (dt i).IsHaarMeasure := fun _ => by unfold dt; infer_instance
  exact (agreeOnImage_iff_transferredExpansion r hW π c b π' c' b' 1 1 μ dt).trans
    (transferredExpansion_eq_iff r hW hz hinj π c b π' c' b' 1 1 μ dt)

include hW hz hinj in
theorem agreeOnImage_iff_eq (hS : S.Nonempty) :
    AgreeOnImage r d W (torusExpansion r c b (z := z) π) (torusExpansion r c' b' (z := z) π') ↔
      torusExpansion r c b (z := z) π = torusExpansion r c' b' (z := z) π' := by
  rw [agreeOnImage_iff r hW hz hinj, torusExpansion_eq_iff r hW hz hinj,
    (Finsupp.mapDomain_injective (traceRow_injective r hS)).eq_iff]

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
