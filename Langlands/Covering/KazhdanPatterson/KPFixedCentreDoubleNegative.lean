import Langlands.Covering.KazhdanPatterson.KPFixedCentreRationalPaired
import Langlands.Covering.KazhdanPatterson.KPFixedCentreWeightedRow

/-! # Simultaneously negative traces at the two auxiliary places -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory HarmonicAnalysis CharacterSeparation
open scoped Classical

variable {I G H : Type} [TopologicalSpace G] [TopologicalSpace H]

/-- On each subfamily that is locally finite on tests, any nonzero member
can be selected with value one, including all its repetitions. -/
def HasKPTraceSeparation (ψ : I → Distribution H) : Prop :=
  ∀ T : Set I, (∀ t : SchwartzBruhat H, {k ∈ T | ψ k t ≠ 0}.Finite) →
    ∀ j, ψ j ≠ 0 → ∃ t : SchwartzBruhat H, ∀ k ∈ T, ψ k t = if ψ k = ψ j then 1 else 0

/-- Use the identity at a level seeing the desired type, then separate the
finitely many visible members inside the same corner. -/
theorem hasKPTraceSeparation_of_models [Group H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [MeasurableSpace H] [BorelSpace H]
    (ν : Measure H) [ν.IsHaarMeasure] {ψ : I → Distribution H}
    (hm : ∀ k, ψ k ≠ 0 → ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (π : Representation ℂ H V) (hπ : IsAdmissible π), π.IsIrreducible ∧
        ψ k = Character.distribution ν π hπ) : HasKPTraceSeparation ψ := by
  intro T hT j hj
  let J := {i : I // ψ i ≠ 0}
  let a : J := ⟨j,hj⟩
  choose V vadd vmod π hπ hp using fun k : J => hm k.val k.property
  obtain ⟨g,d,hd,hg,hsel⟩ := exists_kpCornerSelector ν π hπ (fun k => (hp k).1) a
  have hf := (hT g).preimage (f := (Subtype.val : J → I)) Subtype.val_injective.injOn
  let s := insert a hf.toFinset
  have hs (k : J) (hk : k ∈ s) : d k ≠ 0 := by
    rcases Finset.mem_insert.mp hk with rfl|hk
    · exact hd
    have hn : ψ k.val g ≠ 0 := (hf.mem_toFinset.mp hk).2
    rw [(hp k).2,hg] at hn
    exact fun h => hn (by rw [h,Nat.cast_zero])
  have ha : a ∈ s := Finset.mem_insert_self _ _
  obtain ⟨f,hf0,hfs⟩ := hsel s ha hs
  have he : ψ j f = (d a : ℂ) := by
    change ψ a.val f = _
    rw [(hp a).2,hfs a ha,ite_eq_left (show Nonempty ((π a).Equiv (π a)) from ⟨.refl _⟩)]
  refine ⟨(d a : ℂ)⁻¹ • f,fun i hi => ?_⟩
  rw [map_smul,smul_eq_mul]
  split_ifs with h
  · rw [h,he,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd)]
  suffices h0 : ψ i f = 0 by rw [h0,mul_zero]
  by_cases hn : ψ i = 0
  · simp [hn]
  let k : J := ⟨i,hn⟩
  change ψ k.val f = 0
  rw [(hp k).2]
  by_cases h0 : d k = 0
  · exact hf0 k h0
  have hk : k ∈ s := Finset.mem_insert_of_mem (hf.mem_toFinset.mpr
    ⟨hi,by rw [(hp k).2,hg]; exact Nat.cast_ne_zero.mpr h0⟩)
  rw [hfs k hk,ite_eq_right]
  rintro ⟨e⟩
  apply h
  change ψ k.val = ψ a.val
  rw [(hp k).2,(hp a).2]
  exact Character.distribution_eq_of_equivariant ν (π k) (hπ k) (π a) (hπ a)
    e.toLinearEquiv (fun x y => LinearMap.congr_fun (e.isIntertwining' x) y)

variable {U : Set G} {L : Set H} {p : Distribution G} {q : Distribution H}
    {χ : I → Distribution G} {ψ : I → Distribution H} {B W D : Set I}

/-- A single term, or a positive double term, with a specified nonzero
opposite character requires a negative double term with exactly that
opposite character. Signs refer to the real part relative to the source. -/
theorem HasKPMixedCancellation.negative_in_class
    (h : HasKPMixedCancellation U L p q χ ψ W D) (hs : HasKPTraceSeparation ψ)
    {y : SchwartzBruhat G} (hy : Function.support y ⊆ U) (hp : p y ≠ 0)
    (j : I) (hj : ψ j ≠ 0) (hpos : j ∈ W ∨ j ∈ D ∧ 0 < (χ j y / p y).re) :
    ∃ k ∈ D, ψ k = ψ j ∧ (χ k y / p y).re < 0 := by
  obtain ⟨φ,_,hf⟩ := h
  let T := W ∪ {k ∈ D | χ k y ≠ 0}
  have hfin (t : SchwartzBruhat H) : {k ∈ T | ψ k t ≠ 0}.Finite := by
    obtain ⟨hw,_,hd⟩ := hf t
    refine (hw.union (hd y hy).1).subset ?_
    rintro k ⟨hk,hn⟩
    rcases hk with hk|⟨hk,hn'⟩
    · exact Or.inl (by simpa [Function.mem_support,hk] using hn)
    exact Or.inr (by simpa [Function.mem_support,hk] using mul_ne_zero hn' hn)
  obtain ⟨t,ht⟩ := hs T hfin j hj
  obtain ⟨_,hw,hd⟩ := hf t
  let a := W.indicator (fun k => ψ k t)
  let b := D.indicator (fun k => χ k y * ψ k t)
  have hsum : HasSum (fun k => (a k).re + (b k / p y).re) 0 := by
    have he : φ t + -(p y * φ t) * (p y)⁻¹ = 0 := by field_simp; ring
    simpa only [a,b,div_eq_mul_inv,Complex.add_re,he,Complex.zero_re] using
      Complex.hasSum_re (hw.add (((hd y hy).2).mul_right (p y)⁻¹))
  by_contra! hn
  have ha (k : I) : 0 ≤ (a k).re := by
    by_cases hk : k ∈ W
    · rw [show a k = ψ k t from Set.indicator_of_mem hk _,ht k (Or.inl hk)]
      split <;> simp
    simp [a,hk]
  have hb (k : I) : 0 ≤ (b k / p y).re := by
    by_cases hk : k ∈ D
    · by_cases hv : χ k y = 0
      · simp [b,hk,hv]
      rw [show b k = χ k y * ψ k t from Set.indicator_of_mem hk _,ht k (Or.inr ⟨hk,hv⟩)]
      split_ifs with he
      · rw [mul_one]
        exact hn k hk he
      simp
    simp [b,hk]
  have hle := le_hasSum hsum j fun k _ => add_nonneg (ha k) (hb k)
  refine (not_lt_of_ge hle) ?_
  rcases hpos with hw'|⟨hd',hpos⟩
  · exact add_pos_of_pos_of_nonneg (by simp [a,hw',ht j (Or.inl hw')]) (hb j)
  have hne : χ j y ≠ 0 := by intro he; simp [he] at hpos
  exact add_pos_of_nonneg_of_pos (ha j) (by simpa [b,hd',ht j (Or.inr ⟨hd',hne⟩)] using hpos)

/-- The rationality of the common scalar guarantees a single term with
nonzero real projection, even when the chosen tests have complex traces. -/
theorem HasKPPairedScalar.real_single {z : ℚ}
    (h : HasKPPairedScalar U L p q χ ψ B W D (z : ℂ)) (hz : z ≠ 0)
    {t : SchwartzBruhat H} (ht : Function.support t ⊆ L) (hq : q t ≠ 0) :
    ∃ j ∈ W, (ψ j t / q t).re ≠ 0 := by
  by_contra! hn
  have hs := Complex.hasSum_re ((h.2.1 t ht).mul_right (q t)⁻¹)
  have h0 : HasSum (fun k => (W.indicator (fun i => ψ i t) k * (q t)⁻¹).re) 0 := by
    convert (hasSum_zero (β := I) (α := ℝ)) using 1
    funext k
    by_cases hk : k ∈ W
    · simpa [hk,div_eq_mul_inv] using hn k hk
    simp [hk]
  have he := hs.unique h0
  rw [mul_assoc,mul_inv_cancel₀ hq,mul_one,Complex.ratCast_re] at he
  exact hz (by exact_mod_cast he)

/-- Every pair of detecting tests sees a *single* double exception with
negative real projections at both places. -/
theorem HasKPPairedTrace.double_negative {i : I}
    (h : HasKPPairedTrace U L (χ i) q χ ψ B W D) (hu : HasKPIntegralSpan U χ)
    (hs : HasKPTraceSeparation χ) (hs' : HasKPTraceSeparation ψ)
    {y : SchwartzBruhat G} (hy : Function.support y ⊆ U) (hp : χ i y ≠ 0)
    {t : SchwartzBruhat H} (ht : Function.support t ⊆ L) (hq : q t ≠ 0) :
    ∃ k ∈ D, (χ k y / χ i y).re < 0 ∧ (ψ k t / q t).re < 0 := by
  obtain ⟨z,hz,hz'⟩ := h.rational_scalar hu
  obtain ⟨j,hj,hne⟩ := hz'.real_single hz ht hq
  have hψ : ψ j ≠ 0 := by intro he; simp [he] at hne
  obtain ⟨k,hk,he,hk'⟩ := h.1.negative_in_class hs' hy hp j hψ (Or.inl hj)
  rcases lt_or_gt_of_ne hne with hn|hp'
  · exact ⟨k,hk,hk',he.symm ▸ hn⟩
  have hχ : χ k ≠ 0 := by intro e; simp [e] at hk'
  obtain ⟨l,hl,hel,hl'⟩ := h.2.negative_in_class hs ht hq k hχ (Or.inr ⟨hk,he.symm ▸ hp'⟩)
  exact ⟨l,hl,hel.symm ▸ hk',hl'⟩

end Langlands.KazhdanPatterson
