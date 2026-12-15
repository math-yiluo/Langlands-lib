import Langlands.TraceFormula.ArchimedeanUnitaryCharacterSeparationProof
import Langlands.Representation.Character.CornerTrace

/-! # Finiteness for factored traces of one archimedean type -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.ArchimedeanGL Langlands.TraceFormula
open Langlands.Analysis.OperatorIdeals ArchimedeanUnitary HarmonicAnalysis
open MeasureTheory Filter
open private Langlands.TraceFormula.trace_eq_of_equivalent from
  Langlands.TraceFormula.ArchimedeanUnitaryCharacterSeparationReduction

variable {K : Type} [Field K] [NumberField K] {n : ℕ}
  [MeasurableSpace (InfiniteAdelicGL K n)] [BorelSpace (InfiniteAdelicGL K n)]
  (m : Measure (InfiniteAdelicGL K n)) [m.IsHaarMeasure]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (π : InfiniteAdelicGL K n →* (E →L[ℂ] E))

/-- A single kernel and nonzero trace apply to the entire unitary equivalence class. -/
theorem kpFixedTypeTrace (hi : IsIrreducibleUnitaryRepresentation π) :
    ∃ (g : SmoothCompactKernel K n) (b : ℂ), b ≠ 0 ∧
      ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (σ : InfiniteAdelicGL K n →* (H →L[ℂ] H)) (A : SmoothCompactKernel K n → (H →L[ℂ] H)),
        IsIrreducibleUnitaryRepresentation σ → (∀ f, IsIntegratedOperator m σ f (A f)) →
        UnitarilyEquivalent σ π → operatorTrace (A g) = b := by
  choose B hB hBt using archimedeanUnitaryTraceClass K n m E π hi
  have hne : ∃ g, operatorTrace (B g) ≠ 0 := by
    by_contra! h
    have he := archimedeanUnitaryCharacterSeparation K n m Empty (fun _ => E)
      (fun _ => π) (fun _ => B) E π B (fun _ => 0) 1 (fun _ => hi) (fun _ => hB) hi hB
      (fun g => by simp [h g])
    exact isEmptyElim (he.2 one_ne_zero).choose
  obtain ⟨g, hg⟩ := hne
  refine ⟨g, _, hg, ?_⟩
  intro H _ _ _ σ A hs ha he
  obtain ⟨T, ht, htc⟩ := archimedeanUnitaryTraceClass K n m H σ hs g
  have eq : A g = T := ContinuousLinearMap.ext (fun x => (ha g x).trans (ht x).symm)
  exact Langlands.TraceFormula.trace_eq_of_equivalent hs.1 ha hB he g (eq.symm ▸ htc)

variable {P : Type} [Fintype P] {G : P → Type} [∀ p, Group (G p)]
  [∀ p, TopologicalSpace (G p)] [∀ p, IsTopologicalGroup (G p)]
  [∀ p, T2Space (G p)] [∀ p, LocallyCompactSpace (G p)] [∀ p, TotallyDisconnectedSpace (G p)]
  [∀ p, MeasurableSpace (G p)] [∀ p, BorelSpace (G p)]
  (μ : ∀ p, Measure (G p)) [∀ p, (μ p).IsHaarMeasure] (J : ∀ p, OpenSubgroup (G p))

/-- The term factors through representations having nonzero vectors at every
specified level and a representation at infinity of the prescribed type. -/
def KPFixedTypeTerm (W : (∀ p, SchwartzBruhat (G p)) → SmoothCompactKernel K n → ℂ) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (σ : InfiniteAdelicGL K n →* (H →L[ℂ] H)) (A : SmoothCompactKernel K n → (H →L[ℂ] H)),
    IsIrreducibleUnitaryRepresentation σ ∧ (∀ f, IsIntegratedOperator m σ f (A f)) ∧
    UnitarilyEquivalent σ π ∧
    ∃ (V : P → Type) (_ : ∀ p, AddCommGroup (V p)) (_ : ∀ p, Module ℂ (V p))
      (ρ : ∀ p, Representation ℂ (G p) (V p)) (ha : ∀ p, IsAdmissible (ρ p)),
      (∀ p, Nontrivial (fixedVectors (ρ p) (J p).toSubgroup)) ∧
      ∀ f g, W f g = (∏ p, Character.distribution (μ p) (ρ p) (ha p) (f p)) * operatorTrace (A g)

theorem finite_kpFixedTypeTerm (hi : IsIrreducibleUnitaryRepresentation π)
    (hJ : ∀ p, IsCompact (J p : Set (G p))) {ι : Type*}
    (W : ι → (∀ p, SchwartzBruhat (G p)) → SmoothCompactKernel K n → ℂ)
    (hW : ∀ f g, Summable (fun i => W i f g)) :
    {i | KPFixedTypeTerm m π μ J (W i)}.Finite := by
  obtain ⟨g, b, hb, htrace⟩ := kpFixedTypeTrace m π hi
  let f := fun p => Hecke.TestFunction.subgroupIndicator (J p) (hJ p)
  let v := fun p => (μ p).real (J p : Set (G p))
  have hv (p) : 0 < v p := ENNReal.toReal_pos
    ((J p).isOpen.measure_ne_zero (μ p) ⟨1, (J p).one_mem⟩) (hJ p).measure_lt_top.ne
  have hpos : 0 < (∏ p, v p) * ‖b‖ := mul_pos (Finset.prod_pos fun p _ => hv p)
    (norm_pos_iff.mpr hb)
  have h : ∀ᶠ i in cofinite, ‖W i f g‖ < (∏ p, v p) * ‖b‖ :=
    (hW f g).tendsto_cofinite_zero.norm.eventually (gt_mem_nhds (by simpa using hpos))
  apply (eventually_cofinite.mp h).subset
  rintro i ⟨H, _, _, _, σ, A, hs, ha, he, V, _, _, ρ, hρ, hfix, hfac⟩
  apply not_lt.mpr
  rw [hfac, htrace σ A hs ha he, norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun p _ => (hv p).le) ?_) (norm_nonneg _)
  intro p _
  let := (hρ p).2 (J p)
  have := hfix p
  have hd : 0 < Module.finrank ℂ (fixedVectors (ρ p) (J p).toSubgroup) := Module.finrank_pos
  dsimp only [f]
  rw [Character.distribution_subgroupIndicator, norm_mul, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hv p)]
  exact le_mul_of_one_le_right (hv p).le (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hd.ne'))

end Langlands.KazhdanPatterson
