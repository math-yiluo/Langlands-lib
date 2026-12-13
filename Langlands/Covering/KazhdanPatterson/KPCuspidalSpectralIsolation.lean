import Langlands.Covering.KazhdanPatterson.KPCuspidalSpectralComparisonStatement
import Langlands.TraceFormula.ArchimedeanUnitaryCharacterSeparationProof
import Langlands.TraceFormula.BoundedCharacterSeparationProof
import Langlands.Representation.Character.CornerTrace
import Langlands.Representation.Character.SeparationProof

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Langlands.TraceFormula Langlands.TraceFormula.ArchimedeanUnitary
open Langlands.Global.ArchimedeanGL Langlands.Analysis.OperatorIdeals

private theorem hasSum_some_of_zero {ι : Type} {c : Option ι → ℂ} (h : HasSum c 0) :
    HasSum (fun i => c (some i)) (-c none) := by
  have h' := (Finset.hasSum_iff_compl {none}).mp h
  have he : {x : Option ι | x ∉ ({none} : Finset _)} = Set.range some := by
    ext x
    cases x <;> simp
  simp only [Finset.sum_singleton, zero_sub] at h'
  apply (Function.Injective.hasSum_range_iff (f := c) (g := some) (fun _ _ h => Option.some.inj h)).mp
  rw [← he]
  exact h'

/-- A positive test detecting each covering term suffices to remove the infinite-place
characters after separation by the outside eigenvalues. -/
theorem KPHeckeSpectralComparison.hasSum {K : Type} [Field K] [NumberField K] {r : ℕ}
    {W ι F : Type} {c : F → Option ι → ℂ} (h : KPHeckeSpectralComparison K r W ι F c)
    (hpos : ∀ i, ∃ f, (∀ j, 0 ≤ (c f (some j)).re) ∧ 0 < (c f (some i)).re)
    (f : F) : HasSum (fun i => c f (some i)) (-c f none) := by
  obtain ⟨ms, bs, m, hm, H, nH, iH, cH, σ, A, hσ, hA, J, R, sR, aR, χ, b,
    hleft, hright, hbound, hconj, hsum⟩ := h
  have hfibre (u : F) (g : SmoothCompactKernel K r) :
      HasSum (fun i => c u i * operatorTrace (A i g)) 0 := by
    let d : Option ι ⊕ J → ℂ := Sum.elim (fun i => c u i * operatorTrace (A i g)) (b u g)
    have h0 := hsum u g ∅ (fun _ => 0)
    simp only [Finset.prod_empty, mul_one] at h0
    have hz := boundedCharacterSeparation _ W R χ d h0.summable hbound hconj
      (fun T a => by simpa [d, mul_assoc] using hsum u g T a) (.inl none)
    have he : {k | ∀ w, χ k w = χ (.inl none) w} = Set.range (Sum.inl : Option ι → _ ⊕ J) := by
      ext k
      cases k with
      | inl i => simp [hleft i]
      | inr j =>
        obtain ⟨w, hw⟩ := hright j
        simp only [Set.mem_ofPred_eq, Set.mem_range, reduceCtorEq, exists_false, iff_false]
        exact fun h => hw (h w)
    apply (Function.Injective.hasSum_range_iff (f := d) (g := Sum.inl) Sum.inl_injective).mp
    rw [← he]
    exact hz
  have hclass (u : F) (k : Option ι) :
      HasSum (fun j : {i // UnitarilyEquivalent (σ i) (σ k)} => c u j.val) 0 := by
    exact (archimedeanUnitaryCharacterSeparation K r m _ H σ A (H k) (σ k) (A k) (c u) 0
      hσ hA (hσ k) (hA k) (fun g => by rw [zero_mul]; exact hfibre u g)).1
  have hall (k : Option ι) : UnitarilyEquivalent (σ k) (σ none) := by
    cases k with
    | none => exact ⟨LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl⟩
    | some i =>
      have hn : UnitarilyEquivalent (σ none) (σ (some i)) := by
        by_contra hn
        obtain ⟨u, hu, hi⟩ := hpos i
        have hs := Complex.hasSum_re (hclass u (some i))
        have hle := le_hasSum hs ⟨some i, LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl⟩
          (by
            rintro ⟨_|j, hj⟩ _
            · exact (hn hj).elim
            · exact hu j)
        exact hi.not_ge hle
      obtain ⟨e, he⟩ := hn
      refine ⟨e.symm, fun g x => e.injective ?_⟩
      rw [e.apply_symm_apply, he, e.apply_symm_apply]
  apply hasSum_some_of_zero
  exact (hasSum_subtype_iff_of_support_subset (s := {k | UnitarilyEquivalent (σ k) (σ none)})
    (f := c f) (fun k _ => hall k)).mp (hclass f none)

open Langlands.CharacterSeparation Langlands.HarmonicAnalysis MeasureTheory

/-- Products of normalized compact open tests detect any prescribed tuple and give
nonnegative real parts for every other tuple of admissible characters. -/
theorem exists_positive_product_test {V ι : Type} [Fintype V] {G : V → Type}
    [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)]
    [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)]
    [∀ v, TotallyDisconnectedSpace (G v)] [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
    {U : ι → V → Type} [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
    (π : ∀ i v, Representation ℂ (G v) (U i v)) (hπ : ∀ i v, IsAdmissible (π i v))
    (hirr : ∀ i v, (π i v).IsIrreducible) (i : ι) :
    ∃ f : ∀ v, SchwartzBruhat (G v),
      (∀ j, 0 ≤ (∏ v, Character.distribution (μ v) (π j v) (hπ j v) (f v)).re) ∧
      0 < (∏ v, Character.distribution (μ v) (π i v) (hπ i v) (f v)).re := by
  have hK (v : V) : ∃ K : OpenSubgroup (G v), IsCompact (K : Set (G v)) ∧
      Nontrivial (fixedVectors (π i v) K.toSubgroup) := by
    have := nontrivial_of_isIrreducible (hirr i v)
    obtain ⟨x, hx⟩ := exists_ne (0 : U i v)
    obtain ⟨K, hK, hxK, -⟩ := exists_compactOpen_fixed (hπ i v).1 (hπ i v).1 x x
    exact ⟨K, hK, ⟨⟨⟨x, hxK⟩, 0, fun h => hx (congrArg Subtype.val h)⟩⟩⟩
  choose K hcompact hne using hK
  let f := fun v => Character.cornerTestFunction (μ v) (K v) (hcompact v) 1
  let a := fun j v => Module.finrank ℂ (fixedVectors (π j v) (K v).toSubgroup)
  have he (j : ι) : (∏ v, Character.distribution (μ v) (π j v) (hπ j v) (f v)).re =
      ((∏ v, a j v : ℕ) : ℝ) := by
    rw [← Complex.natCast_re, Nat.cast_prod]
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    have := (hπ j v).2 (K v)
    unfold f
    rw [Character.distribution_cornerTestFunction, map_one]
    exact LinearMap.trace_one ℂ _
  refine ⟨f, fun j => (he j).symm ▸ Nat.cast_nonneg _, ?_⟩
  rw [he, Nat.cast_pos]
  refine Finset.prod_pos fun v _ => ?_
  have := (hπ i v).2 (K v)
  have := hne v
  exact Module.finrank_pos

end Langlands.KazhdanPatterson
