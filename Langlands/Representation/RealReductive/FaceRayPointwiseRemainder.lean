import Langlands.Analysis.HolomorphicRayCoefficientRecovery
import Langlands.Representation.RealReductive.FaceExpansionRayLimit
import Batteries.Tactic.OpenPrivate

/-! # Pointwise exponential decay of the nonneutral face-ray terms -/

noncomputable section

set_option autoImplicit false

open Filter Set Polynomial

namespace Langlands.RealReductive.CoefficientExpansion

open private eventually_rayExpansion from Langlands.Representation.RealReductive.FaceExpansionRayLimit
open private eventually_polynomial_mul_decay from Langlands.Analysis.HolomorphicRayCoefficientRecovery

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

def faceRayRemainder (E : CoefficientExpansion P
    (R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact)) (f : G → ℂ)
    {B : Set P.ComplexDual} [Fintype B] (H : P.splitPart)
    (a : R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact) (t : ℝ) : ℂ :=
  normalizedFaceValue f a H t -
    ∑ ν : B, (E.rayPolynomial ν.val a H).eval (t : ℂ) * Complex.exp (ν.val H * (t : ℂ))

/-- At each face slice point, subtracting a finite set of exponents leaves
an exponentially decaying remainder if all other exponents have a
common negative real-part gap on the ray. -/
def FaceRayPointwiseRemainderStatement : Prop :=
  ∀ (E : CoefficientExpansion P (R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact))
    (f : G → ℂ), E.IsFaceExpansion f →
    ∀ (H : P.splitPart), H ∈ P.openPositiveChamber →
      ∀ {B : Set P.ComplexDual} [Fintype B] (δ : ℝ), 0 < δ →
        (∀ ν ∈ E.exponents, ν ∉ B → (ν H).re ≤ -δ) →
        ∀ a : R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact,
          ∃ (C T : ℝ), 0 ≤ C ∧ ∀ t ≥ T,
            ‖faceRayRemainder P E f (B := B) H a t‖ ≤ C * Real.exp (-(δ / 2) * t)

set_option maxHeartbeats 650000 in
theorem faceRayPointwiseRemainder : FaceRayPointwiseRemainderStatement P := by
  intro E f hE H hH B _ δ hδ hgap a
  let rest : Set P.ComplexDual := {ν | ν ∈ E.exponents ∧ ν ∉ B}
  let term (ν : P.ComplexDual) (t : ℝ) :=
    (E.rayPolynomial ν a H).eval (t : ℂ) * Complex.exp (ν H * (t : ℂ))
  have hdis : Disjoint B rest := Set.disjoint_left.mpr fun _ h hrest => hrest.2 h
  obtain ⟨T, hT⟩ := eventually_atTop.mp (eventually_rayExpansion hE a hH)
  obtain ⟨C, hC, htail⟩ := Langlands.Analysis.exponentialPolynomialTailBound
    (fun ν : rest => E.rayPolynomial ν.val a H) (fun ν => ν.val H) E.degreeBound T δ hδ
    (fun ν => E.natDegree_rayPolynomial_le ν.val a H)
    (fun ν => hgap ν.val ν.property.1 ν.property.2)
    (fun j => (hT (T + (j.val : ℝ)) (by simp)).1.subtype rest)
  obtain ⟨U, hU⟩ := eventually_atTop.mp (eventually_polynomial_mul_decay E.degreeBound hδ)
  refine ⟨C * Real.exp (δ * (T + E.degreeBound)), max U (T + E.degreeBound), by positivity, ?_⟩
  intro t ht
  have htD : T + E.degreeBound ≤ t := (le_max_right _ _).trans ht
  have htT : T ≤ t := (le_add_of_nonneg_right (by positivity)).trans htD
  have hs : HasSum (fun ν => term ν t) (normalizedFaceValue f a H t) := (hT t htT).2
  have hsupport : Function.support (fun ν => term ν t) ⊆ B ∪ rest := by
    intro ν hν
    by_cases hmem : ν ∈ B
    · exact Or.inl hmem
    · refine Or.inr ⟨?_, hmem⟩
      by_contra hn
      exact hν (by simp [term, E.rayPolynomial_eq_zero_of_notMem_exponents hn])
  have hsplit := Summable.tsum_union_disjoint (f := fun ν => term ν t) hdis
    (hs.summable.subtype _) (hs.summable.subtype _)
  have hsum : normalizedFaceValue f a H t = (∑ ν : B, term ν.val t) + ∑' ν : rest, term ν.val t := by
    rw [← hs.tsum_eq, ← tsum_subtype_eq_of_support_subset hsupport, hsplit, tsum_fintype]
  have hrem : faceRayRemainder P E f (B := B) H a t = ∑' ν : rest, term ν.val t := by
    change normalizedFaceValue f a H t - (∑ ν : B, term ν.val t) = _
    rw [hsum, add_sub_cancel_left]
  rw [hrem]
  obtain ⟨hpos, hbound⟩ := htail t htD
  calc
    _ ≤ ∑' ν : rest, ‖term ν.val t‖ := norm_tsum_le_tsum_norm hpos
    _ ≤ C * ((1 + |t|) ^ E.degreeBound * Real.exp (-δ * (t - (T + E.degreeBound)))) := hbound
    _ = (C * Real.exp (δ * (T + E.degreeBound))) * ((1 + |t|) ^ E.degreeBound * Real.exp (-δ * t)) := by
      rw [show -δ * (t - (T + E.degreeBound)) = δ * (T + E.degreeBound) + -δ * t by ring, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hU t ((le_max_left _ _).trans ht)) (by positivity)

end Langlands.RealReductive.CoefficientExpansion
