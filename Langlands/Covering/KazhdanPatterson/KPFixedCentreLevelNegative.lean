import Langlands.Covering.KazhdanPatterson.KPFixedCentreRationalPaired
import Langlands.Representation.Character.SeparationProof

/-! # Negative character contributions at small levels -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory HarmonicAnalysis CharacterSeparation Finset
open scoped Classical

variable {G H I : Type} [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure]
    {U : Set G} {L : Set H} {χ : I → Distribution G} {ψ : I → Distribution H}
    {W D : Set I} {j : I}

/-- For each finite list of nonzero single terms, all sufficiently small
levels see those terms and force a lower bound on the total negative
contribution from the double terms. The level is uniform in the probe. -/
def HasKPLevelBounds (U : Set G) (χ : I → Distribution G) (j : I) (ψ : I → Distribution H)
    (W D : Set I) : Prop :=
  (∃ x, IsKPIntegralProbe U χ j x) ∧ (∃ k ∈ W, ψ k ≠ 0) ∧
  ∀ l : Finset I, (∀ k ∈ l, k ∈ W ∧ ψ k ≠ 0) → ∃ K : OpenSubgroup H,
    ∀ V : OpenSubgroup H, V ≤ K → ∃ (hV : IsCompact (V : Set H)) (d : I → ℕ),
      (∀ k, ψ k (Character.cornerTestFunction ν V hV 1) = d k) ∧ (∀ k ∈ l, 0 < d k) ∧
      ∀ x, IsKPIntegralProbe U χ j x → ∃ s : Finset I,
        (∀ k, k ∈ s ↔ k ∈ D ∧ x k < 0 ∧ 0 < d k) ∧
        x j * (∑ k ∈ l, (d k : ℤ)) ≤ ∑ k ∈ s, -x k * d k

variable (hm : ∀ k, ψ k ≠ 0 → ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
  (π : Representation ℂ H V) (hπ : IsAdmissible π), π.IsIrreducible ∧
    ψ k = Character.distribution ν π hπ)
include hm in
private theorem positive_level (l : Finset I) (hl : ∀ k ∈ l, ψ k ≠ 0) :
    ∃ K : OpenSubgroup H, IsCompact (K : Set H) ∧ ∀ k ∈ l, ∀ V : OpenSubgroup H,
      V ≤ K → ∀ hV : IsCompact (V : Set H), ψ k (Character.cornerTestFunction ν V hV 1) ≠ 0 := by
  induction l using Finset.induction_on with
  | empty =>
    obtain ⟨K,_,hK,_⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance H ∅ ⊤
    exact ⟨K,hK,by simp⟩
  | @insert k l _ ih =>
    obtain ⟨K,hK,hpos⟩ := ih (fun i hi => hl i (mem_insert_of_mem hi))
    obtain ⟨A,_,_,π,hπ,hir,he⟩ := hm k (hl k (mem_insert_self ..))
    have := nontrivial_of_isIrreducible hir
    obtain ⟨a,ha⟩ := exists_ne (0 : A)
    obtain ⟨J,_,hfix,_⟩ := exists_compactOpen_fixed hπ.1 hπ.1 a a
    refine ⟨K ⊓ J,hK.of_isClosed_subset (K ⊓ J : OpenSubgroup H).isClosed inf_le_left,?_⟩
    intro i hi V hv hV
    rcases mem_insert.mp hi with rfl | hi
    · let := hπ.2 V
      have hmem : a ∈ fixedVectors π V.toSubgroup := fun u => hfix ⟨u.val,(hv u.property).2⟩
      have : Nontrivial (fixedVectors π V.toSubgroup) :=
        ⟨⟨⟨a,hmem⟩,0,fun h => ha (congrArg Subtype.val h)⟩⟩
      rw [he, Character.distribution_cornerTestFunction, map_one, LinearMap.trace_one]
      exact Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    · exact hpos i hi V (le_trans hv inf_le_left) hV

include hm in
/-- Dimension weights at the other place apply to all oriented integral
tests, even though the corner identity need not have elliptic support. -/
theorem HasKPPairedTrace.level_bounds {q : Distribution H} {B : Set I}
    (h : HasKPPairedTrace U L (χ j) q χ ψ B W D) (hu : HasKPIntegralSpan U χ) :
    HasKPLevelBounds ν U χ j ψ W D := by
  obtain ⟨θ,hθ,_⟩ := h.2
  refine ⟨hu.probe hθ.1,?_,?_⟩
  · obtain ⟨φ,⟨⟨t,ht,ht'⟩,c,hc,hφ⟩,hs⟩ := h.1
    by_contra! hn
    have he : W.indicator (fun k => ψ k t) = 0 := by
      funext k
      by_cases hk : k ∈ W <;> simp [hk,hn]
    have h0 := (hs t).2.1
    rw [he,hφ t ht] at h0
    exact mul_ne_zero hc ht' (h0.unique hasSum_zero)
  intro l hl
  obtain ⟨K,hK,hpos⟩ := positive_level ν hm l (fun k hk => (hl k hk).2)
  refine ⟨K,?_⟩
  intro V hv
  have hV := hK.of_isClosed_subset V.isClosed hv
  let t := Character.cornerTestFunction ν V hV 1
  have hdim (k : I) : ∃ m : ℕ, ψ k t = m := by
    by_cases hk : ψ k = 0
    · exact ⟨0,by simp [hk]⟩
    obtain ⟨A,_,_,π,hπ,_,he⟩ := hm k hk
    let := hπ.2 V
    refine ⟨Module.finrank ℂ (fixedVectors π V.toSubgroup),?_⟩
    unfold t
    rw [he, Character.distribution_cornerTestFunction, map_one, LinearMap.trace_one]
  choose d hd using hdim
  refine ⟨hV,d,hd,?_,?_⟩
  · intro k hk
    exact Nat.pos_of_ne_zero (fun he => hpos k hk V hv hV ((hd k).trans (by simp [he])))
  intro x hx
  obtain ⟨s,hs,hb⟩ := h.1.negative_bound hx t d hd
  exact ⟨s,hs,hb l (fun k hk => (hl k hk).1)⟩

omit [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H] in
/-- In particular every integral probe takes a negative value on some
double term with nonzero opposite character. -/
theorem HasKPLevelBounds.negative (h : HasKPLevelBounds ν U χ j ψ W D)
    {x : I → ℤ} (hx : IsKPIntegralProbe U χ j x) :
    ∃ k ∈ D, x k < 0 ∧ ψ k ≠ 0 := by
  obtain ⟨i,hi,hne⟩ := h.2.1
  obtain ⟨K,hK⟩ := h.2.2 {i} (by simpa using And.intro hi hne)
  obtain ⟨hV,d,hd,hpos,hb⟩ := hK K le_rfl
  obtain ⟨s,hs,hle⟩ := hb x hx
  rw [sum_singleton] at hle
  have hdi : (0 : ℤ) < d i := by exact_mod_cast hpos i (mem_singleton_self _)
  have hp := (mul_pos hx.1 hdi).trans_le hle
  obtain ⟨k,hk,_⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
  obtain ⟨hkD,hneg,hdk⟩ := (hs k).mp hk
  refine ⟨k,hkD,hneg,fun he => (Nat.cast_ne_zero.mpr hdk.ne' : (d k : ℂ) ≠ 0) ?_⟩
  simpa [he] using (hd k).symm

end Langlands.KazhdanPatterson
