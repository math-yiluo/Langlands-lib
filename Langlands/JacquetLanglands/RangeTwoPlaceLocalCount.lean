import Langlands.JacquetLanglands.SupercuspidalMatchingTraceSelection
import Langlands.JacquetLanglands.DivisionTraceCount

/-! # Counting with a two-place identity: a supercuspidal pair at the first place

A finite identity of sums of products of characters at two places where `D₁`, `D₂` are division
algebras, valid for matching cuspidal tests at the first place and matching elliptic and regular
tests at the second, with at most one split term. If one division term is, at the first place,
the Jacquet–Langlands partner `τ` of a square-integrable supercuspidal `ρ`, it is the only
division term with that first component, and the split term exists, is `ρ` at the first place
and square-integrable with the second component of the division term as partner at the second.
See the paired Markdown. -/

noncomputable section

namespace Langlands.JacquetLanglands

open Classification HarmonicAnalysis MeasureTheory
open Langlands.BaseChange (IsEllipticSupported HasVanishingConstantTerms)

variable {F₁ : Type} [Field F₁] [ValuativeRel F₁] [TopologicalSpace F₁]
  [IsNonarchimedeanLocalField F₁] [CharZero F₁]
  {D₁ : Type} [DivisionRing D₁] [Algebra F₁ D₁] [FiniteDimensional F₁ D₁]
  [Algebra.IsCentral F₁ D₁] [TopologicalSpace D₁] [IsModuleTopology F₁ D₁]
  {F₂ : Type} [Field F₂] [ValuativeRel F₂] [TopologicalSpace F₂]
  [IsNonarchimedeanLocalField F₂] [CharZero F₂]
  {D₂ : Type} [DivisionRing D₂] [Algebra F₂ D₂] [FiniteDimensional F₂ D₂]
  [Algebra.IsCentral F₂ D₂] [TopologicalSpace D₂] [IsModuleTopology F₂ D₂]

/-- **The two-place count.** Let `σ₁ k`, `σ₂ k` (`k` in a finite type) be irreducible
admissible representations of `D₁ˣ`, `D₂ˣ`, and `π₁ l`, `π₂ l` (`l` in a type with at most one
element) irreducible admissible representations of `GL_{r+1}(F₁)`, `GL_{r+1}(F₂)`, with `π₂ l`
generic with unitary central character. Suppose that for all matching pairs `(f₁, f₁')` with
`f₁` of vanishing constant terms and all matching pairs `(f₂, f₂')` of an elliptic and a regular
test,
`∑ k, tr σ₁ k (f₁') tr σ₂ k (f₂') = ∑ l, tr π₁ l (f₁) tr π₂ l (f₂)`.
Let `ρ` be square-integrable and supercuspidal with Jacquet–Langlands partner `τ ≃ σ₁ k₀`.
Assuming `SupercuspidalCoefficientDivisionMatchingTraceStatement` and the local correspondence,
`k₀` is the only `k` with `σ₁ k ≃ τ`, and some `π₁ l` is equivalent to `ρ` while `π₂ l` is
square-integrable with a Jacquet–Langlands partner equivalent to `σ₂ k₀`. -/
theorem rangeTwoPlaceLocalCount
    (hNM : SupercuspidalCoefficientDivisionMatchingTraceStatement.{0, 0, 0})
    (hJL : JacquetLanglandsCharZeroStatement.{0, 0, 0})
    {r : ℕ} (hn₂ : Module.finrank F₂ D₂ = (r + 1) ^ 2)
    {K : Type} [Fintype K] (σ₁ : K → SmoothRep.{0, 0, 0} ℂ D₁ˣ)
    (σ₂ : K → SmoothRep.{0, 0, 0} ℂ D₂ˣ)
    (hσ₁ : ∀ k, IsAdmissible (σ₁ k).representation)
    (hσ₁irr : ∀ k, (σ₁ k).representation.IsIrreducible)
    (hσ₂ : ∀ k, IsAdmissible (σ₂ k).representation)
    (hσ₂irr : ∀ k, (σ₂ k).representation.IsIrreducible)
    {L : Type} [Fintype L] [Subsingleton L]
    (π₁ : L → SmoothRep.{0, 0, 0} ℂ (GeneralLinear (r + 1) F₁))
    (hπ₁ : ∀ l, IsAdmissible (π₁ l).representation)
    (hπ₁irr : ∀ l, (π₁ l).representation.IsIrreducible)
    (π₂ : L → SmoothRep.{0, 0, 0} ℂ (GeneralLinear (r + 1) F₂))
    (ψ₂ : UnitaryAdditiveCharacter F₂) (hπ₂ : ∀ l, Whittaker.IsGeneric ψ₂ r (π₂ l).representation)
    (ω₂ : ∀ l, UnitaryCentralCharacter (π₂ l).representation)
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (GeneralLinear (r + 1) F₁) V) (τ : Representation ℂ D₁ˣ W)
    (hρτ : IsJacquetLanglandsPair F₁ D₁ (r + 1) ρ τ) (hsq : IsSquareIntegrable ρ)
    (hsc : GeneralLinear.IsSupercuspidal ρ)
    (k₀ : K) (hk₀ : Nonempty ((σ₁ k₀).representation.Equiv τ)) :
    letI : MeasurableSpace (GeneralLinear (r + 1) F₁) := borel _
    letI : BorelSpace (GeneralLinear (r + 1) F₁) := ⟨rfl⟩
    letI : MeasurableSpace D₁ˣ := borel _
    letI : BorelSpace D₁ˣ := ⟨rfl⟩
    letI : MeasurableSpace (GeneralLinear (r + 1) F₂) := borel _
    letI : BorelSpace (GeneralLinear (r + 1) F₂) := ⟨rfl⟩
    letI : MeasurableSpace D₂ˣ := borel _
    letI : BorelSpace D₂ˣ := ⟨rfl⟩
    letI := JacquetLanglands.isTopologicalRing F₁ D₁
    letI := JacquetLanglands.isTopologicalRing F₂ D₂
    letI := generalLinear_t2Space F₁ (r + 1)
    letI := generalLinear_locallyCompactSpace F₁ (r + 1)
    letI := generalLinear_totallyDisconnectedSpace F₁ (r + 1)
    letI := units_isTopologicalGroup F₁ D₁
    letI := units_t2Space F₁ D₁
    letI := units_locallyCompactSpace F₁ D₁
    letI := units_totallyDisconnectedSpace F₁ D₁
    letI := generalLinear_t2Space F₂ (r + 1)
    letI := generalLinear_locallyCompactSpace F₂ (r + 1)
    letI := generalLinear_totallyDisconnectedSpace F₂ (r + 1)
    letI := units_isTopologicalGroup F₂ D₂
    letI := units_t2Space F₂ D₂
    letI := units_locallyCompactSpace F₂ D₂
    letI := units_totallyDisconnectedSpace F₂ D₂
    ∀ (μ₁ : Measure (GeneralLinear (r + 1) F₁)) [μ₁.IsHaarMeasure]
      (μ₁' : Measure D₁ˣ) [μ₁'.IsHaarMeasure]
      (μ₂ : Measure (GeneralLinear (r + 1) F₂)) [μ₂.IsHaarMeasure]
      (μ₂' : Measure D₂ˣ) [μ₂'.IsHaarMeasure],
      (∀ (f₁ : SchwartzBruhat (GeneralLinear (r + 1) F₁)) (f₁' : SchwartzBruhat D₁ˣ)
        (f₂ : SchwartzBruhat (GeneralLinear (r + 1) F₂)) (f₂' : SchwartzBruhat D₂ˣ),
        HasVanishingConstantTerms (f₁ : GeneralLinear (r + 1) F₁ → ℂ) →
        AreMatching μ₁ μ₁' (f₁ : GeneralLinear (r + 1) F₁ → ℂ) (f₁' : D₁ˣ → ℂ) →
        IsEllipticSupported (f₂ : GeneralLinear (r + 1) F₂ → ℂ) →
        IsDivisionRegularSupported F₂ D₂ (f₂' : D₂ˣ → ℂ) →
        AreMatching μ₂ μ₂' (f₂ : GeneralLinear (r + 1) F₂ → ℂ) (f₂' : D₂ˣ → ℂ) →
        ∑ k, Character.distribution μ₁' (σ₁ k).representation (hσ₁ k) f₁' *
            Character.distribution μ₂' (σ₂ k).representation (hσ₂ k) f₂' =
          ∑ l, Character.distribution μ₁ (π₁ l).representation (hπ₁ l) f₁ *
            Character.distribution μ₂ (π₂ l).representation (hπ₂ l).2.1 f₂) →
      (∀ k, Nonempty ((σ₁ k).representation.Equiv τ) → k = k₀) ∧
      ∃ (l : L) (B : SmoothRep.{0, 0, 0} ℂ D₂ˣ),
        Nonempty ((π₁ l).representation.Equiv ρ) ∧ IsSquareIntegrable (π₂ l).representation ∧
        IsJacquetLanglandsSmoothPair F₂ D₂ (r + 1) (π₂ l) B ∧
        Nonempty ((σ₂ k₀).representation.Equiv B.representation) := by
  classical
  let : MeasurableSpace (GeneralLinear (r + 1) F₁) := borel _
  have : BorelSpace (GeneralLinear (r + 1) F₁) := ⟨rfl⟩
  let : MeasurableSpace D₁ˣ := borel _
  have : BorelSpace D₁ˣ := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear (r + 1) F₂) := borel _
  have : BorelSpace (GeneralLinear (r + 1) F₂) := ⟨rfl⟩
  let : MeasurableSpace D₂ˣ := borel _
  have : BorelSpace D₂ˣ := ⟨rfl⟩
  have := JacquetLanglands.isTopologicalRing F₁ D₁
  have := JacquetLanglands.isTopologicalRing F₂ D₂
  have := generalLinear_t2Space F₁ (r + 1)
  have := generalLinear_locallyCompactSpace F₁ (r + 1)
  have := generalLinear_totallyDisconnectedSpace F₁ (r + 1)
  have := units_isTopologicalGroup F₁ D₁
  have := units_t2Space F₁ D₁
  have := units_locallyCompactSpace F₁ D₁
  have := units_totallyDisconnectedSpace F₁ D₁
  have := generalLinear_t2Space F₂ (r + 1)
  have := generalLinear_locallyCompactSpace F₂ (r + 1)
  have := generalLinear_totallyDisconnectedSpace F₂ (r + 1)
  have := units_isTopologicalGroup F₂ D₂
  have := units_t2Space F₂ D₂
  have := units_locallyCompactSpace F₂ D₂
  have := units_totallyDisconnectedSpace F₂ D₂
  intro μ₁ _ μ₁' _ μ₂ _ μ₂' _ hid
  -- the selecting pair at the first place
  obtain ⟨f₁, f₁', hc₁, hm₁, ht, hrel, hzD, hzG⟩ :=
    exists_supercuspidalMatchingTraceSelection (Nat.succ_pos r) μ₁ μ₁' ρ τ hNM σ₁ hσ₁ hσ₁irr
      π₁ hπ₁ hπ₁irr hρτ hsq hsc
  set t := Character.distribution μ₁' τ hρτ.isAdmissible_right f₁' with ht_def
  have hD : ∀ k, Character.distribution μ₁' (σ₁ k).representation (hσ₁ k) f₁' =
      if Nonempty ((σ₁ k).representation.Equiv τ) then t else 0 := by
    intro k
    split_ifs with h
    · obtain ⟨e⟩ := h
      rw [Character.distribution_eq_of_equiv μ₁' (hσ₁ k) hρτ.isAdmissible_right e]
    · exact hzD k ⟨fun e => h ⟨e⟩⟩
  have hG : ∀ l, Character.distribution μ₁ (π₁ l).representation (hπ₁ l) f₁ =
      if Nonempty ((π₁ l).representation.Equiv ρ) then (-1) ^ r * t else 0 := by
    intro l
    split_ifs with h
    · obtain ⟨e⟩ := h
      rw [Character.distribution_eq_of_equiv μ₁ (hπ₁ l) hρτ.isAdmissible e, hrel,
        Nat.succ_sub_one]
    · exact hzG l ⟨fun e => h ⟨e⟩⟩
  -- the identity at the second place
  let K' := {k : K // Nonempty ((σ₁ k).representation.Equiv τ)}
  let L' := {l : L // Nonempty ((π₁ l).representation.Equiv ρ)}
  have hid' : ∀ (f₂ : SchwartzBruhat (GeneralLinear (r + 1) F₂)) (f₂' : SchwartzBruhat D₂ˣ),
      IsEllipticSupported (f₂ : GeneralLinear (r + 1) F₂ → ℂ) →
      IsDivisionRegularSupported F₂ D₂ (f₂' : D₂ˣ → ℂ) →
      AreMatching μ₂ μ₂' (f₂ : GeneralLinear (r + 1) F₂ → ℂ) (f₂' : D₂ˣ → ℂ) →
      ∑ k : K', Character.distribution μ₂' (σ₂ k.1).representation (hσ₂ k.1) f₂' =
        (-1) ^ r * ∑ l : L', Character.distribution μ₂ (π₂ l.1).representation
          (hπ₂ l.1).2.1 f₂ := by
    intro f₂ f₂' he hr hm
    have h := hid f₁ f₁' f₂ f₂' hc₁ hm₁ he hr hm
    simp only [hD, hG, ite_mul, zero_mul] at h
    rw [← Finset.sum_filter, ← Finset.sum_filter] at h
    have e₁ : ∑ k : K', Character.distribution μ₂' (σ₂ k.1).representation (hσ₂ k.1) f₂' =
        ∑ k ∈ Finset.univ.filter (fun k => Nonempty ((σ₁ k).representation.Equiv τ)),
          Character.distribution μ₂' (σ₂ k).representation (hσ₂ k) f₂' :=
      by rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    have e₂ : ∑ l : L', Character.distribution μ₂ (π₂ l.1).representation (hπ₂ l.1).2.1 f₂ =
        ∑ l ∈ Finset.univ.filter (fun l => Nonempty ((π₁ l).representation.Equiv ρ)),
          Character.distribution μ₂ (π₂ l).representation (hπ₂ l).2.1 f₂ :=
      by rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    rw [e₁, e₂]
    have h' : t * ∑ k ∈ Finset.univ.filter (fun k => Nonempty ((σ₁ k).representation.Equiv τ)),
          Character.distribution μ₂' (σ₂ k).representation (hσ₂ k) f₂' =
        t * ((-1) ^ r * ∑ l ∈ Finset.univ.filter
          (fun l => Nonempty ((π₁ l).representation.Equiv ρ)),
          Character.distribution μ₂ (π₂ l).representation (hπ₂ l).2.1 f₂) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, h]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    exact mul_left_cancel₀ ht h'
  obtain ⟨hone, l', B, hsq₂, hpair, hB⟩ := exists_jacquetLanglandsPartner_of_matching_trace_sum
    hJL hn₂ (fun k : K' => σ₂ k.1) (fun k => hσ₂ k.1) (fun k => hσ₂irr k.1)
    (fun l : L' => π₂ l.1) ψ₂ (fun l => hπ₂ l.1) (fun l => ω₂ l.1) ⟨k₀, hk₀⟩ μ₂ μ₂' hid'
  exact ⟨fun k hk => congrArg Subtype.val (hone ⟨k, hk⟩), l'.1, B, l'.2, hsq₂, hpair, hB⟩

end Langlands.JacquetLanglands
