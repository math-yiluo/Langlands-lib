import Langlands.Covering.KazhdanPatterson.KPFixedCentreRegularRay
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSourceRow
import Langlands.Representation.Character.CornerTrace
import Langlands.Representation.Hecke.CommonInvarianceProof

/-! # Removing a regular place in product comparisons -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis BaseChange Unramified
open scoped Classical

/-- The unit of a sufficiently small compact open corner has nonnegative
integral traces, nonzero on every admissible representation where `f` has
nonzero trace. The same unit works for the entire family. -/
theorem exists_kpIntegralTraceTest {I G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (π : ∀ i, Representation ℂ G (V i)) (hπ : ∀ i, IsAdmissible (π i)) (f : SchwartzBruhat G) :
    ∃ (g : SchwartzBruhat G) (c : I → ℕ),
      (∀ i, Character.distribution μ (π i) (hπ i) g = (c i : ℂ)) ∧
      ∀ i, Character.distribution μ (π i) (hπ i) f ≠ 0 → c i ≠ 0 := by
  obtain ⟨K, _, hK, hf⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G {f} ⊤
  refine ⟨Character.cornerTestFunction μ K hK 1,
    fun i => Module.finrank ℂ (fixedVectors (π i) K.toSubgroup), ?_, ?_⟩
  · intro i
    have := (hπ i).2 K
    rw [Character.distribution_cornerTestFunction, map_one]
    exact LinearMap.trace_one ℂ _
  · intro i hne hz
    apply hne
    exact Character.distribution_cornerTestFunction_of_finrank_eq_zero μ (π i) (hπ i) K hK hz
      ⟨(Hecke.HeckeAlgebra.toTestFunction μ).symm f, hf f (Finset.mem_singleton_self f)⟩

variable {r : ℕ} {I P : Type} [Fintype P] {G : P → Type} [∀ v, Group (G v)]
    [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)]
    [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)] [∀ v, TotallyDisconnectedSpace (G v)]
    [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    {U : Option I → P → Type} [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]

/-- Regular comparisons with a fixed auxiliary indicator and arbitrary free
local tests, including the source models at the index `none`. -/
def HasKPRegularProductComparison (l : Option I → ℕ)
    (m : Option I → Multiset (Fin (r + 1) → ℂˣ)) (A : Option I → Prop)
    (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
    (π : ∀ i v, Representation ℂ (G v) (U i v)) (hπ : ∀ i v, IsAdmissible (π i v)) : Prop :=
  ∀ f : ∀ v, SchwartzBruhat (G v), HasKPRegularWeightComparison l m (fun i =>
    if A i then ∏ v, Character.distribution (μ v) (π i v) (hπ i v) (f v) else 0)

namespace HasKPRegularProductComparison

variable {l : Option I → ℕ} {m : Option I → Multiset (Fin (r + 1) → ℂˣ)}
  {A : Option I → Prop} {μ : ∀ v, Measure (G v)} [∀ v, (μ v).IsHaarMeasure]
  {π : ∀ i v, Representation ℂ (G v) (U i v)} {hπ : ∀ i v, IsAdmissible (π i v)}

/-- Replace all free tests by corner units simultaneously to obtain the
integral comparison controlling the support of the given product. -/
theorem integral (h : HasKPRegularProductComparison l m A μ π hπ)
    (f : ∀ v, SchwartzBruhat (G v)) :
    ∃ c : Option I → ℕ, HasKPRegularWeightComparison l m (fun i => (c i : ℂ)) ∧
      ∀ i, (if A i then ∏ v, Character.distribution (μ v) (π i v) (hπ i v) (f v) else 0) ≠ 0 →
        c i ≠ 0 := by
  choose g n he hn using fun v => exists_kpIntegralTraceTest (μ v) (fun i => π i v)
    (fun i => hπ i v) (f v)
  refine ⟨fun i => if A i then ∏ v, n v i else 0, ?_, ?_⟩
  · simpa only [he, Nat.cast_ite, Nat.cast_zero, Nat.cast_prod] using h g
  · intro i
    by_cases hi : A i
    · simp only [ite_eq_left hi, Finset.prod_ne_zero_iff]
      exact fun hp v hv => hn v i (hp v hv)
    · simp [hi]

/-- Filter the product comparison by the spherical parameter at the extra
place. No automorphic finiteness hypothesis is required. -/
theorem isolate (h : HasKPRegularProductComparison l m A μ π hπ)
    (hl : ∀ i, l i ≠ 0) (b : Option I → Fin (r + 1) → ℂˣ)
    (spherical : Option I → Prop) (hsp : spherical none) (hs : HasWeylJacquetSupport b spherical m)
    (z : ℂˣ) (hz : ∀ i, A i → m i ≠ 0 → ∏ j, (b i ^ l i) j = z) :
    let label := fun i => Eigenvalues.power (Eigenvalues.ofTuple (b i)) (l i)
    ∀ f : ∀ v, SchwartzBruhat (G v), HasSum (fun i =>
      (if A (some i) ∧ spherical (some i) ∧ label (some i) = label none then (1 : ℂ) else 0) *
        ∏ v, Character.distribution (μ v) (π (some i) v) (hπ (some i) v) (f v))
      (if A none then ∏ v, Character.distribution (μ v) (π none v) (hπ none v) (f v) else 0) := by
  intro label f
  obtain ⟨c, hc, hdom⟩ := h.integral f
  have hr := hc.spherical_of_integral hl b spherical hsp hs (h f) hdom z (fun i hi =>
    hz i (by by_contra hn; simp [hn] at hi))
  refine hr.congr_fun fun i => ?_
  by_cases ha : A (some i) <;> simp [ha, label, ite_mul]

/-- With the source selected, the remaining identity is a normalized source
row on the free places. -/
theorem sourceRow (h : HasKPRegularProductComparison l m A μ π hπ) (hA : A none)
    (hl : ∀ i, l i ≠ 0) (b : Option I → Fin (r + 1) → ℂˣ)
    (spherical : Option I → Prop) (hsp : spherical none) (hs : HasWeylJacquetSupport b spherical m)
    (z : ℂˣ) (hz : ∀ i, A i → m i ≠ 0 → ∏ j, (b i ^ l i) j = z) :
    let label := fun i => Eigenvalues.power (Eigenvalues.ofTuple (b i)) (l i)
    HasKPSourceRow (fun i => A (some i) ∧ spherical (some i) ∧ label (some i) = label none) μ
      (fun i => π (some i)) (fun i => hπ (some i)) (π none) (hπ none) := by
  intro label f
  have ht := h.isolate hl b spherical hsp hs z hz f
  rw [ite_eq_left hA] at ht
  refine ht.congr_fun fun i => ?_
  by_cases hi : A (some i) ∧ spherical (some i) ∧ label (some i) = label none
  · rw [ite_eq_left hi, ite_eq_left hi]
  · rw [ite_eq_right hi, ite_eq_right hi]

end HasKPRegularProductComparison
end Langlands.KazhdanPatterson
