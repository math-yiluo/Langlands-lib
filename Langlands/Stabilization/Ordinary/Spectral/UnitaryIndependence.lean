import Langlands.Stabilization.Ordinary.FormalReduction
import Langlands.TraceFormula.Ordinary.UnitaryClass
import Langlands.Global.AdelicHilbertReproduction
import Langlands.Representation.Archimedean.FiniteIndexInductionDecomposition
import Langlands.Representation.RealReductive.UnitaryTraceSeparation
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Independence of summable ordinary character expansions -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.RealReductive Langlands.TraceFormula Langlands.TraceFormula.Ordinary
open scoped CompactlySupported ComplexConjugate

namespace Langlands.Stabilization.Ordinary.Spectral

universe u v w

variable {H : Type u} [Group H] [TopologicalSpace H]

/-- The Hilbert action on the irreducible copy used in the ordinary character. -/
def hilbertAction (M : UnitaryModel.{u,v} H) : HilbertRepresentation.{u,v} H where
  Space := M.P.space
  action := IsotypicTrace.restrictAction (boundedAction M.ρ M.isometry) M.P.space
    (M.P.invariant M.isometry)
  continuous_action := Global.continuous_action_of_isometric_orbits _
    (fun g x => M.isometry g x.val) (fun x => (M.continuous x.val).subtype_mk _)

theorem hilbertAction_unitary (M : UnitaryModel.{u,v} H) : (hilbertAction M).IsUnitary :=
  IsotypicTrace.restrictAction_inner _ _ (M.P.invariant M.isometry)
    (TwistedDiscrete.boundedAction_inner M.isometry)

theorem hilbertAction_irreducible (M : UnitaryModel.{u,v} H) :
    (hilbertAction M).IsIrreducible :=
  ⟨Submodule.nontrivial_iff_ne_bot.mpr M.P.irreducible.2.1,
    IsotypicTrace.restrictAction_irreducible _ _ (M.P.invariant M.isometry)
      (M.P.minimal M.isometry)⟩

theorem hilbertAction_eq_iff (π σ : UnitaryClass.{u,v} H) :
    (hilbertAction π.model).IsEquivalent (hilbertAction σ.model) ↔ π = σ := by
  constructor
  · rintro ⟨e, he⟩
    have hn : e.toContinuousLinearMap ≠ 0 := by
      intro h
      have hz : e π.model.P.point = 0 := DFunLike.congr_fun h π.model.P.point
      have hp := e.injective (hz.trans e.map_zero.symm)
      exact (norm_ne_zero_iff.mp (π.model.P.norm_point.trans_ne one_ne_zero)) hp
    obtain ⟨u, hu⟩ := Archimedean.exists_linearIsometryEquiv_of_nonzero_boundedIntertwiner
      _ _ (hilbertAction_unitary π.model) (hilbertAction_unitary σ.model)
      (hilbertAction_irreducible π.model) (hilbertAction_irreducible σ.model)
      ⟨e.toContinuousLinearMap, he⟩ hn
    simpa only [UnitaryClass.ofModel_model] using
      (UnitaryClass.ofModel_eq_iff π.model σ.model).mpr ⟨u, hu⟩
  · rintro rfl
    exact ⟨ContinuousLinearEquiv.refl ℂ _, fun _ _ => rfl⟩

section Operators

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem square_trace {I : Type w} (b : HilbertBasis I ℂ E) (A : E →L[ℂ] E)
    (h : IsTraceClass (A.adjoint ∘L A)) :
    Summable (fun i => ‖A (b i)‖ ^ 2) ∧
    ‖operatorTrace (A.adjoint ∘L A)‖ = ∑' i, ‖A (b i)‖ ^ 2 := by
  obtain ⟨hs, ht⟩ := operatorTraceBasis E _ I b h
  have hd (i : I) : inner ℂ (b i) ((A.adjoint ∘L A) (b i)) = (↑(‖A (b i)‖ ^ 2) : ℂ) := by
    rw [ContinuousLinearMap.comp_apply, A.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    simp
  simp only [hd, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at hs
  refine ⟨hs, ?_⟩
  rw [ht, traceIn]
  simp only [hd, ← Complex.ofReal_tsum, Complex.norm_real]
  exact Real.norm_of_nonneg (tsum_nonneg fun i => sq_nonneg _)

private theorem square_trace_ne_zero (A : E →L[ℂ] E) (hA : A ≠ 0)
    (h : IsTraceClass (A.adjoint ∘L A)) : operatorTrace (A.adjoint ∘L A) ≠ 0 := by
  obtain ⟨I, b, _⟩ := exists_hilbertBasis ℂ E
  obtain ⟨hs, ht⟩ := square_trace b A h
  intro h0
  rw [h0, norm_zero] at ht
  have hz (i : I) : A (b i) = 0 := by
    have hle := hs.le_tsum i (fun j _ => sq_nonneg ‖A (b j)‖)
    rw [← ht] at hle
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  apply hA
  ext x : 1
  have hh := (b.hasSum_repr x).mapL A
  simp only [map_smul, hz, smul_zero] at hh
  exact hh.unique hasSum_zero

end Operators

private theorem mem_sum_vectors {κ : Type w} (π : κ → HilbertRepresentation.{u,v} H)
    (A : ∀ i, (π i).Space →L[ℂ] (π i).Space) (c : κ → ℂ)
    (ht : ∀ i, IsTraceClass ((A i).adjoint ∘L A i))
    (hs : Summable fun i => c i * operatorTrace ((A i).adjoint ∘L A i))
    {I : κ → Type v} (b : ∀ i, HilbertBasis (I i) ℂ (π i).Space)
    (t : κ → ℂ) (htc : ∀ i, ‖t i‖ ^ 2 = ‖c i‖) :
    Memℓp (fun p : Sigma I => t p.1 • A p.1 (b p.1 p.2)) 2 := by
  apply memℓp_gen
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, mul_pow, htc]
  refine (summable_sigma_of_nonneg (f := fun p : Sigma I =>
    ‖c p.1‖ * ‖A p.1 (b p.1 p.2)‖ ^ 2)
    (fun p => mul_nonneg (norm_nonneg _) (sq_nonneg _))).mpr ⟨?_, ?_⟩
  · intro i
    exact (square_trace (b i) (A i) (ht i)).1.mul_left ‖c i‖
  · refine hs.norm.congr fun i => ?_
    rw [norm_mul, (square_trace (b i) (A i) (ht i)).2, ← tsum_mul_left]

set_option maxHeartbeats 750000 in
/-- Separating a summable relation of traces of translates of positive squares.
Only the summability at the identity is needed to build both Hilbert sum vectors. -/
theorem translatedSquares_eq_zero {κ : Type w} (π : κ → HilbertRepresentation.{u,v} H)
    (hu : ∀ i, (π i).IsUnitary) (hi : ∀ i, (π i).IsIrreducible)
    (hne : ∀ i j, i ≠ j → ¬ (π i).IsEquivalent (π j))
    (A : ∀ i, (π i).Space →L[ℂ] (π i).Space) (c : κ → ℂ)
    (ht : ∀ g i, IsTraceClass ((A i).adjoint ∘L (π i).action g ∘L A i))
    (hs : Summable fun i => c i * operatorTrace ((A i).adjoint ∘L A i))
    (hz : ∀ g, ∑' i, c i * operatorTrace ((A i).adjoint ∘L (π i).action g ∘L A i) = 0)
    (k : κ) (hk : A k ≠ 0) : c k = 0 := by
  classical
  have ht1 (i : κ) : IsTraceClass ((A i).adjoint ∘L A i) := by
    simpa [ContinuousLinearMap.one_def] using ht 1 i
  choose r hr using fun i => IsAlgClosed.exists_pow_nat_eq (c i) zero_lt_two
  have hb (i : κ) : ∃ I : Type v, Nonempty (HilbertBasis I ℂ (π i).Space) := by
    obtain ⟨S, b, _⟩ := exists_hilbertBasis ℂ (π i).Space
    exact ⟨S, ⟨b⟩⟩
  choose I hI using hb
  let b := fun i => Classical.choice (hI i)
  let E := lp (fun p : Sigma I => (π p.1).Space) 2
  have hm := mem_sum_vectors π A c ht1 hs b
  have hrn (i : κ) : ‖r i‖ ^ 2 = ‖c i‖ := by rw [← norm_pow, hr]
  let X : E := ⟨_, hm r hrn⟩
  let Z : E := ⟨_, hm (fun i => conj (r i)) (fun i => by rw [Complex.norm_conj, hrn])⟩
  let d (g : H) (p : Sigma I) := inner ℂ (Z p) ((π p.1).action g (X p))
  have hd (g : H) : Summable (d g) :=
    lp.summable_inner Z (HilbertRepresentation.lpUnitaryAction (π ∘ Sigma.fst)
      (fun p => hu p.1) g X)
  have hd' (g : H) (i : κ) : Summable (fun j => d g ⟨i, j⟩) :=
    (hd g).comp_injective (sigma_mk_injective : Function.Injective (Sigma.mk i))
  have htrace (g : H) (i : κ) : ∑' j, d g ⟨i, j⟩ =
      c i * operatorTrace ((A i).adjoint ∘L (π i).action g ∘L A i) := by
    rw [(operatorTraceBasis _ _ _ (b i) (ht g i)).2, traceIn, ← tsum_mul_left]
    apply tsum_congr
    intro j
    change inner ℂ (conj (r i) • A i (b i j)) ((π i).action g (r i • A i (b i j))) = _
    simp only [map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply,
      star_star, ← mul_assoc, ← pow_two, hr, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
  have hall (g : H) : ∑' p, d g p = 0 := by
    rw [(hd g).tsum_sigma' (hd' g)]
    simp only [htrace, hz]
  have hblock : (∑' p : Sigma I, if p.1 = k then d 1 p else 0) = 0 :=
    HilbertRepresentation.tsum_matrixCoefficient_block_eq_zero Sigma.fst π hu hi hne X Z hall k 1
  have hsblock : Summable (fun p : Sigma I => if p.1 = k then d 1 p else 0) :=
    (hd 1).indicator {p | p.1 = k}
  have hsrow (i : κ) : Summable (fun j : I i => if i = k then d 1 ⟨i, j⟩ else 0) := by
    by_cases h : i = k
    · subst i
      simpa only [ite_true] using hd' 1 k
    · simp [h]
  rw [hsblock.tsum_sigma' hsrow, tsum_eq_single k] at hblock
  · simp [htrace, ContinuousLinearMap.one_def] at hblock
    exact hblock.resolve_right (square_trace_ne_zero _ hk (ht1 k))
  · intro i h
    simp [h]

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  (μ : Measure H) [IsFiniteMeasureOnCompacts μ] (s : Set (UnitaryClass.{u,v} H))
  (U : Set C_c(H, ℂ))

/-- Each selected class detects some `f` whose translated convolution squares
are represented simultaneously on all selected classes by tests in `U`.
This specifies the identity at the operator level, including traceability. -/
def HasTranslatedSquares : Prop :=
  ∀ k : s, ∃ f : C_c(H, ℂ), k.val.model.integrated μ f ≠ 0 ∧
    ∀ g : H, ∃ h ∈ U, ∀ i : s, i.val.Traceable μ h ∧
      i.val.model.integrated μ h = (i.val.model.integrated μ f).adjoint ∘L
        (hilbertAction i.val.model).action g ∘L i.val.model.integrated μ f

variable {μ s U}

/-- The ordinary independence argument of Arthur, *A stable trace formula* III,
§9, pp. 131–132, with summability in place of any finiteness of the support. -/
theorem HasTranslatedSquares.independentOn (hU : HasTranslatedSquares μ s U) :
    IndependentOn (fun (i : s) f => i.val.character μ f) U := by
  intro c hs hz
  funext k
  obtain ⟨f, hk, hf⟩ := hU k
  let π := fun i : s => hilbertAction i.val.model
  let A : ∀ i : s, (π i).Space →L[ℂ] (π i).Space := fun i => i.val.model.integrated μ f
  have he (g : H) : ∃ h ∈ U, ∀ i : s,
      IsTraceClass ((A i).adjoint ∘L (π i).action g ∘L A i) ∧
      i.val.character μ h = operatorTrace ((A i).adjoint ∘L (π i).action g ∘L A i) := by
    obtain ⟨h, hu, ht⟩ := hf g
    refine ⟨h, hu, fun i => ?_⟩
    rw [← show i.val.model.integrated μ h = (A i).adjoint ∘L (π i).action g ∘L A i from (ht i).2]
    exact ⟨(ht i).1, rfl⟩
  apply translatedSquares_eq_zero π (fun i => hilbertAction_unitary i.val.model)
    (fun i => hilbertAction_irreducible i.val.model)
    (fun i j hij h => hij (Subtype.ext ((hilbertAction_eq_iff _ _).mp h))) A c _ _ _ k hk
  · intro g i
    obtain ⟨h, _, ht⟩ := he g
    exact (ht i).1
  · obtain ⟨h, hu, ht⟩ := he 1
    refine (hs h hu).congr fun i => ?_
    simp [(ht i).2, ContinuousLinearMap.one_def]
  · intro g
    obtain ⟨h, hu, ht⟩ := he g
    rw [← hz h hu]
    exact tsum_congr fun i => congrArg (c i * ·) (ht i).2.symm

open Langlands.QuotientIntegration

/-- It suffices to test the characters on any family of lifts covering the
central projections of the tests in `U`. -/
theorem HasTranslatedSquares.independentOn_of_lifts [IsTopologicalGroup H]
    (hU : HasTranslatedSquares μ s U) {Z : Subgroup H} (hZ : Z ≤ Subgroup.center H)
    {χ : Z →* Circle} (hχ : ∀ i : s, i.val.HasCharacter χ)
    (μZ : Measure Z) [Measure.IsMulRightInvariant μZ]
    [MeasurableSpace (LeftQuotient Z)] {ν : Measure (LeftQuotient Z)}
    (hν : IsCompatible Z μ μZ ν) {T : Type w} (lift : T → C_c(H, ℂ)) (V : Set T)
    (hV : ∀ f ∈ U, ∃ t ∈ V, CentralLift.project μZ χ f = CentralLift.project μZ χ (lift t)) :
    IndependentOn (fun (i : s) t => i.val.character μ (lift t)) V := by
  intro c hs hz
  have he (f : C_c(H, ℂ)) (hf : f ∈ U) : ∃ t ∈ V,
      (fun i : s => c i * i.val.character μ f) =
        fun i : s => c i * i.val.character μ (lift t) := by
    obtain ⟨t, ht, h⟩ := hV f hf
    refine ⟨t, ht, funext fun i => congrArg (c i * ·) ?_⟩
    exact (i.val.character_eq_of_project_eq μ f hZ (hχ i) μZ hν h).1
  apply hU.independentOn c
  · intro f hf
    obtain ⟨t, ht, h⟩ := he f hf
    rw [h]
    exact hs t ht
  · intro f hf
    obtain ⟨t, ht, h⟩ := he f hf
    exact (congrArg tsum h).trans (hz t ht)

end Langlands.Stabilization.Ordinary.Spectral
