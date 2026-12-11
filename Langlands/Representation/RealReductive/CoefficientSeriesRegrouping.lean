import Langlands.Representation.RealReductive.CoefficientAsymptoticsStatement
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! # Grouping polynomial-exponential terms of equal weight -/

noncomputable section

open Set
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.RealReductive.CoefficientExpansion

universe u v x t

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R} {X : Type x} {T : Type t}

local notation "Polynomials" => MvPolynomial (Fin (Module.finrank ℝ P.splitPart)) ℂ

/-- Evaluate a polynomial in the fixed split basis and multiply by the normalized exponential. -/
def polynomialTerm (ν : P.ComplexDual) (q : Polynomials) (H : P.splitPart) : ℂ :=
  q.eval (fun i => Complex.ofReal ((Module.finBasis ℝ P.splitPart).repr H i)) *
    Complex.exp (ν H - (P.rho H : ℂ))

/-- Sum a uniformly bounded family of polynomials over each finite frequency fiber. -/
def ofFiniteFibers (freq : T → P.ComplexDual) (q : T → X → Polynomials)
    (hfibers : ∀ ν, Finite {p // freq p = ν}) (N : ℕ)
    (hdegree : ∀ p a, (q p a).totalDegree ≤ N) : CoefficientExpansion P X where
  polynomial ν a :=
    letI := @Fintype.ofFinite _ (hfibers ν)
    ∑ p : {p // freq p = ν}, q p a
  degreeBound := N
  totalDegree_le ν a := by
    let := @Fintype.ofFinite _ (hfibers ν)
    exact MvPolynomial.totalDegree_finsetSum_le fun p _ => hdegree p a

theorem term_ofFiniteFibers (freq : T → P.ComplexDual) (q : T → X → Polynomials)
    (hfibers : ∀ ν, Finite {p // freq p = ν}) (N : ℕ) (hdegree : ∀ p a, (q p a).totalDegree ≤ N)
    (ν : P.ComplexDual) (a : X) (H : P.splitPart) :
    (ofFiniteFibers freq q hfibers N hdegree).term ν a H =
      ∑' p : {p // freq p = ν}, polynomialTerm (freq p) (q p a) H := by
  let := @Fintype.ofFinite _ (hfibers ν)
  rw [tsum_fintype]
  change MvPolynomial.eval _ (∑ p : {p // freq p = ν}, q p a) * _ = _
  rw [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  simp only [polynomialTerm, p.property]

theorem exponents_ofFiniteFibers_subset_range
    (freq : T → P.ComplexDual) (q : T → X → Polynomials)
    (hfibers : ∀ ν, Finite {p // freq p = ν}) (N : ℕ) (hdegree : ∀ p a, (q p a).totalDegree ≤ N) :
    (ofFiniteFibers freq q hfibers N hdegree).exponents ⊆ range freq := by
  rintro ν ⟨a, H, h⟩
  by_contra hn
  let : IsEmpty {p // freq p = ν} := ⟨fun p => hn ⟨p, p.property⟩⟩
  exact h (by simp [coefficient, ofFiniteFibers])

/-- Grouping an absolutely summable family by the fibers of any map preserves
absolute summability of the resulting sums. -/
theorem summable_norm_tsum_fiberwise {E B : Type*} [NormedAddCommGroup E]
    {f : T → E} (h : Summable fun p => ‖f p‖) (key : T → B) :
    Summable fun b => ‖∑' p : {p // key p = b}, f p‖ := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun b => norm_tsum_le_tsum_norm (h.subtype (key ⁻¹' {b})))
  exact (h.hasSum.tsum_fiberwise key).summable

/-- The polynomial sum on each fiber gives the absolute regrouping of the
original family of normalized terms. -/
theorem hasSum_ofFiniteFibers (freq : T → P.ComplexDual) (q : T → X → Polynomials)
    (hfibers : ∀ ν, Finite {p // freq p = ν}) (N : ℕ) (hdegree : ∀ p a, (q p a).totalDegree ≤ N)
    (a : X) (H : P.splitPart) {b : ℂ}
    (habs : Summable fun p => ‖polynomialTerm (freq p) (q p a) H‖)
    (hsum : HasSum (fun p => polynomialTerm (freq p) (q p a) H) b) :
    Summable (fun ν => ‖(ofFiniteFibers freq q hfibers N hdegree).term ν a H‖) ∧
      HasSum (fun ν => (ofFiniteFibers freq q hfibers N hdegree).term ν a H) b := by
  simp only [term_ofFiniteFibers]
  exact ⟨summable_norm_tsum_fiberwise habs freq, hsum.tsum_fiberwise freq⟩

end Langlands.RealReductive.CoefficientExpansion
