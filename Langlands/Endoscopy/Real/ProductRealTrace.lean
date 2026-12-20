import Langlands.Endoscopy.Real.ProductRealOrbit
import Langlands.Representation.Archimedean.HarishChandraRegularCharacterProof

/-! # The scalar test from a compact Cartan formula for the trace character -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField Manifold ContDiff
open MeasureTheory Langlands.Archimedean

namespace Langlands.Endoscopy.Real.ProductGlobalization

open NumberField Parameter

universe u v w uG uV
variable {s : Shape} {D : RealData.{w} s} {x : RealSum} {k : s.I → ℕ} {a : D.Z →* ℂˣ}

namespace Cartan

/-- The substitutions actually used in the compact formula, in the fixed
coordinates of the ordered parameter. -/
structure Terms (s : Shape) where
  moves : Finset (Move s)
  nonempty : moves.Nonempty
  parity : s.NO % 2 = 1 ∨ ∀ w ∈ moves, ∀ v ∈ moves, flips w = flips v

namespace Terms

variable (W : Terms s) (q : ℂ)

def coeff (w : Move s) : ℂ := if w ∈ W.moves then q else 0

theorem oriented : Oriented (W.coeff q) := by
  refine W.parity.imp_right fun hp w v hw hv => hp w ?_ v ?_
  · by_contra hn; exact hw (by simp [coeff, hn])
  · by_contra hn; exact hv (by simp [coeff, hn])

theorem evaluate (C : Chamber s k) (t : Coordinates s) :
    expansion C.place k (W.coeff q) t =
      q * ∑ w ∈ W.moves, (numerator C.place k (act w t) : ℂ) / roots (act w t) := by
  rw [expansion, Finset.mul_sum]
  simp only [coeff, ite_mul, zero_mul, ite_div, zero_div, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, mul_div_assoc]

theorem exists_ne (hq : q ≠ 0) (C : Chamber s k) :
    ∃ t, Regular t ∧ expansion C.place k (W.coeff q) t ≠ 0 := by
  obtain ⟨w,hw⟩ := W.nonempty
  exact C.nonvanishing (W.oriented q) ⟨w, by simpa [coeff, hw] using hq⟩

end Terms
end Cartan

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type uG} [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace H G] [LieGroup I ∞ G] [MeasurableSpace G] [BorelSpace G]
  {K : Subgroup G} {μ : Measure G} [μ.IsHaarMeasure]

namespace Cartan

/-- A compact Cartan slice for the product, with the first argument fixed.
The tested homomorphism is into the actual group centre. -/
structure Slice (I : ModelWithCorners ℝ E H) (G : Type uG) [Group G] [TopologicalSpace G]
    [ChartedSpace H G] [LieGroup I ∞ G] (a : D.Z →* ℂˣ) where
  point : Coordinates s → G
  center : D.Z →* Subgroup.center G
  regular : ∀ t, Regular t → IsHarishChandraRegular I (point t)
  translate_eq : ∀ z t, Regular t → point (translate (a z) t) = (center z : G) * point t

/-- Inputs for one packet member. The scalar action is on vectors and
the compact formula refers to the trace of integrated operators. -/
structure Restriction (S : Slice I G a) (μ : Measure G) [μ.IsHaarMeasure]
    (π : IrreducibleUnitaryHilbertRepresentation.{uG,uV} G K) (x : RealSum) (C : Chamber s k) where
  terms : Terms s
  scalar : ∀ z (v : π.Space), π.action (S.center z) v = (D.centre x z : ℂ) • v
  formula : ∀ Θ : G → ℂ, π.IsRegularCharacterFunction I μ Θ →
    ∃ q : ℂ, q ≠ 0 ∧ ∀ t, Regular t → Θ (S.point t) =
      q * ∑ w ∈ terms.moves, (numerator C.place k (act w t) : ℂ) / roots (act w t)

variable [I.Boundaryless] {S : Slice I G a}
  {π : IrreducibleUnitaryHilbertRepresentation.{uG,uV} G K} {C : Chamber s k}

theorem Restriction.character (R : Restriction S μ π x C)
    (hG : IsHarishChandraClass (G := G) I) (hK : IsCompact (K : Set G))
    (hmax : ∀ L : Subgroup G, IsCompact (L : Set G) → K ≤ L → L = K) :
    Nonempty (Character a x k) := by
  obtain ⟨Θ,hΘ⟩ := harishChandraRegularCharacter E H I G hG K hK hmax μ π
  obtain ⟨q,hq,hform⟩ := R.formula Θ hΘ
  refine ⟨⟨C.place, R.terms.coeff q, Θ ∘ S.point, ?_, ?_, ?_⟩⟩
  · intro t ht
    rw [Function.comp_apply, hform t ht, R.terms.evaluate]
  · intro z t ht
    rw [Function.comp_apply, Function.comp_apply, S.translate_eq z t ht]
    exact hΘ.2.1 (S.center z) _ (R.scalar z) _
  · obtain ⟨t,ht,hn⟩ := R.terms.exists_ne q hq C
    exact ⟨t,ht, by rwa [Function.comp_apply, hform t ht, ← R.terms.evaluate]⟩

end Cartan

/-- It suffices to exhibit one member for each discrete class with the
compact character formula in the chosen orientation. -/
theorem Discrete.common_of_trace [I.Boundaryless] (hx : Discrete D x k) (B : ℕ)
    (hs : DirectSumLStatement.{0}) (hc : D.AcceptsStandard) (ha : a ^ 2 = 1)
    (S : Cartan.Slice I G a) (hG : IsHarishChandraClass (G := G) I)
    (hK : IsCompact (K : Set G))
    (hmax : ∀ L : Subgroup G, IsCompact (L : Set G) → K ≤ L → L = K)
    (h : ∀ (y : RealSum) (l : s.I → ℕ) (hy : Discrete D y l),
      ∃ π : IrreducibleUnitaryHilbertRepresentation.{uG,uV} G K,
        Nonempty (Cartan.Restriction S μ π y hy.chamber)) :
    let P := (scalarChart D a ha).problem B s.scalarResidues hx hs hc 1
    ∀ {F : Type u} [Field F] [NumberField F] {L : Type v} [Field L] [NumberField L]
      (T : CentralTests s F) (U : CentralTests s L) (u₀ : InfinitePlace F) (t : InfinitePlace L),
      CommonScales P u₀ (T.corrected P u₀ 1) t (U.corrected P t 1) := by
  apply hx.common_of_cartan B hs hc a ha
  intro y l hy
  obtain ⟨π,⟨R⟩⟩ := h y l hy
  exact R.character hG hK hmax

end Langlands.Endoscopy.Real.ProductGlobalization
