import Langlands.Representation.RealReductive.OrthogonalSumGlobalCharacter
import Langlands.Representation.RealReductive.RegularHaar
import Langlands.Representation.RealReductive.FullSliceRegularCharacter
import Langlands.Representation.RealReductive.IrreducibleTraceClassProof
import Langlands.Representation.RealReductive.VoganPrincipalSeriesDecomposition
import Langlands.Representation.RealReductive.HilbertRepresentationTransport
import Langlands.Representation.RealReductive.VoganStagedInduction

/-! # From regular characters on the full slice to an orthogonal sum -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Langlands.Archimedean Langlands.Analysis.OperatorIdeals
open scoped Classical InnerProductSpace
namespace Langlands.RealReductive
open private hasGlobalTrace_iff globalIntegratedOperator
  from Langlands.Representation.RealReductive.GlobalCharacterProof
open private uliftInnerProductSpace from Langlands.Representation.RealReductive.HilbertRepresentationTransport

universe u v w w' i k
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {R : RealReductiveGroup A G}
  {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {π : HilbertRepresentation.{v,w'} G}
  {ι : Type k} [Fintype ι] {τ : ι → HilbertRepresentation.{v,w} G}

/-- A finite sum identity on regular elements, with the trivial split character. -/
def HasRegularCharacterSum (R : RealReductiveGroup A G) (μ : Measure R.zeroGroup)
    (π : HilbertRepresentation.{v,w'} G) {ι : Type k} [Fintype ι]
    (τ : ι → HilbertRepresentation.{v,w} G) : Prop :=
  ∃ (Θ : R.zeroGroup → ℂ) (Φ : ι → R.zeroGroup → ℂ),
    IsRegularCharacterFunction (R := R) π 1 μ Θ ∧
    (∀ a, IsRegularCharacterFunction (R := R) (τ a) 1 μ (Φ a)) ∧
    ∀ g : R.zeroGroup, R.IsRegular (g : G) → Θ g = ∑ a, Φ a g

/-- On a full slice the regular representative integrates to the ordinary character
for the pushforward of the slice Haar measure. -/
theorem IsRegularCharacterFunction.character_fullSlice {Θ : R.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction (R := R) π 1 μ Θ)
    (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (hπ : HasGlobalCharacter R π (μ.map (R.fullSliceEquiv h₀))) (f : GlobalTestFunction R) :
    character π (μ.map (R.fullSliceEquiv h₀)) f =
      ∫ g : R.zeroGroup, f.val (g : G) * Θ g ∂μ := by
  let e := R.fullSliceEquiv h₀
  let : (μ.map e).IsHaarMeasure := e.isHaarMeasure_map μ
  have hf : f.val ∈ TestFunction R 1 := (R.mem_testFunction_of_fullSlice h₀ hs).mpr f.property
  refine ((hasGlobalTrace_iff R π (μ.map e) f _).mp (hπ.2.1 f)).2.symm.trans ?_
  refine Eq.trans ?_ ((hasTraceOn_iff_integratedOperator π μ (⟨f.val, hf⟩ : TestFunction R 1) _).mp
    (hΘ.2.2 f.val hf)).2
  apply congrArg operatorTrace
  ext1 x
  change (∫ g : G, f.val g • π.action g x ∂μ.map e) =
    ∫ g : R.zeroGroup, f.val (g : G) • π.action g x ∂μ
  exact e.toHomeomorph.measurableEmbedding.integral_map (μ := μ) (fun g : G => f.val g • π.action g x)

/-- Regular elements have full measure, so the regular identity suffices for all tests. -/
theorem HasRegularCharacterSum.hasGlobalCharacterSum (h : HasRegularCharacterSum R μ π τ)
    (hR : R.IsConnectedRealPoints) (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (hπ : HasGlobalCharacter R π (μ.map (R.fullSliceEquiv h₀)))
    (hτ : ∀ a, HasGlobalCharacter R (τ a) (μ.map (R.fullSliceEquiv h₀))) :
    HasGlobalCharacterSum R (μ.map (R.fullSliceEquiv h₀)) π τ := by
  obtain ⟨Θ, Φ, hΘ, hΦ, he⟩ := h
  intro f
  have hf : f.val ∈ TestFunction R 1 := (R.mem_testFunction_of_fullSlice h₀ hs).mpr f.property
  rw [hΘ.character_fullSlice h₀ hs hπ]
  calc
    _ = ∫ g : R.zeroGroup, ∑ a, f.val (g : G) * Φ a g ∂μ := by
      apply integral_congr_ae
      filter_upwards [R.ae_isRegular_zeroGroup hR μ] with g hg
      rw [he g hg, Finset.mul_sum]
    _ = _ := by
      rw [integral_finsetSum _ (fun a _ => (hΦ a).2.1 f.val hf)]
      exact Finset.sum_congr rfl fun a _ => ((hΦ a).character_fullSlice h₀ hs (hτ a) f).symm

section Isometries
variable {ρ : ι → HilbertRepresentation.{v,i} G}

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
/-- Equivalent Hilbert models for the summands give the same orthogonal decomposition. -/
theorem HilbertRepresentation.IsOrthogonalSumOf.of_summandIsometries
    (h : π.IsOrthogonalSumOf ρ) (e : ∀ a, (τ a).Space ≃ₗᵢ[ℂ] (ρ a).Space)
    (he : ∀ a g x, e a ((τ a).action g x) = (ρ a).action g (e a x)) :
    π.IsOrthogonalSumOf τ := by
  obtain ⟨j, hj, ho, hs⟩ := h
  refine ⟨fun a => (j a).comp (e a).toLinearIsometry, fun a => ⟨?_, ?_⟩,
    fun a b hab x y => ho a b hab (e a x) (e b y), ?_⟩
  · refine HilbertRepresentation.IsIrreducible.of_linearIsometryEquiv (e a).symm ?_ (hj a).1
    intro g x
    apply (e a).injective
    rw [he, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  · exact fun g x => (congrArg (j a) (he a g x)).trans ((hj a).2 g _)
  · intro x
    obtain ⟨z, rfl⟩ := hs x
    refine ⟨fun a => (e a).symm (z a), Finset.sum_congr rfl fun a _ => ?_⟩
    exact congrArg (j a) ((e a).apply_symm_apply (z a))

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [Fintype ι] in
private theorem exists_liftFamily (τ : ι → HilbertRepresentation.{v,w} G) :
    ∃ (ρ : ι → HilbertRepresentation.{v,max w i} G) (e : ∀ a, (τ a).Space ≃ₗᵢ[ℂ] (ρ a).Space),
      ∀ a g x, e a ((τ a).action g x) = (ρ a).action g (e a x) := by
  let (a : ι) := uliftInnerProductSpace.{w,i} (τ a).Space
  let L (a : ι) : (τ a).Space ≃ₗᵢ[ℂ] ULift.{i} (τ a).Space :=
    (LinearIsometryEquiv.ulift ℂ (τ a).Space).symm
  exact ⟨fun a => (τ a).transport (L a), fun a => (τ a).transportEquiv (L a),
    fun a => (τ a).transportEquiv_intertwines (L a)⟩

private theorem hasGlobalCharacter_of_unitary_irreducible (hI : R.IsInnerType)
    (m : Measure G) [m.IsHaarMeasure] (hi : π.IsIrreducible) (hu : π.IsUnitary) :
    HasGlobalCharacter R π m :=
  (irreducibleTraceClass A G R π hI hi (R.isAdmissible_of_isIrreducible_isUnitary π hi hu)).2.1 m

private theorem hasGlobalCharacter_of_summand (hI : R.IsInnerType)
    (m : Measure G) [m.IsHaarMeasure] (h : π.IsOrthogonalSumOf ρ) (hu : π.IsUnitary)
    (a : ι) : HasGlobalCharacter R (ρ a) m := by
  obtain ⟨j, hj, -, -⟩ := h
  refine hasGlobalCharacter_of_unitary_irreducible hI m (hj a).1 ?_
  intro g x y
  rw [← (j a).inner_map_map, (hj a).2 g x, (hj a).2 g y, hu, (j a).inner_map_map]

end Isometries

set_option maxHeartbeats 620000 in
/-- A finite unitary orthogonal sum with a global character is determined by its
regular character on the full slice, even for summands in different universes. -/
theorem HasRegularCharacterSum.isOrthogonalSumOf {κ : Type*} [Fintype κ]
    {σ : κ → HilbertRepresentation.{v,i} G} (h : HasRegularCharacterSum R μ π τ)
    (hR : R.IsConnectedRealPoints) (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (hπ : HasGlobalCharacter R π (μ.map (R.fullSliceEquiv h₀)))
    (hu : π.IsUnitary) (hd : π.IsOrthogonalSumOf σ)
    (htu : ∀ a, (τ a).IsUnitary) (hti : ∀ a, (τ a).IsIrreducible) :
    π.IsOrthogonalSumOf τ := by
  let m := μ.map (R.fullSliceEquiv h₀)
  let : m.IsHaarMeasure := hπ.1
  have hI := connectedRealPointsInnerType A G R hR
  obtain ⟨σ', e, he⟩ := exists_liftFamily.{v,i,w} σ
  obtain ⟨τ', b, hb⟩ := exists_liftFamily.{v,w,i} τ
  have hd' : π.IsOrthogonalSumOf σ' := by
    refine hd.of_summandIsometries (fun a => (e a).symm) ?_
    intro a g x
    apply (e a).injective
    rw [he, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  have hu' (a : ι) : (τ' a).IsUnitary :=
    HilbertRepresentation.IsUnitary.of_linearIsometryEquiv (b a) (hb a) (htu a)
  have hi' (a : ι) : (τ' a).IsIrreducible :=
    HilbertRepresentation.IsIrreducible.of_linearIsometryEquiv (b a) (hb a) (hti a)
  have hτ' (a : ι) := hasGlobalCharacter_of_unitary_irreducible hI m (hi' a) (hu' a)
  have heq : HasRegularCharacterSum R μ π τ' := by
    obtain ⟨Θ, Φ, hΘ, hΦ, heq⟩ := h
    refine ⟨Θ, Φ, hΘ, fun a => ⟨(hΦ a).1, (hΦ a).2.1, fun f hf => ?_⟩, heq⟩
    exact HasTraceOn.of_linearIsometryEquiv (b a) (hb a) ((hΦ a).2.2 f hf)
  exact (hd'.of_hasGlobalCharacterSum hu hπ (hasGlobalCharacter_of_summand hI m hd' hu)
    hτ' hu' hi' (heq.hasGlobalCharacterSum hR h₀ hs hπ hτ')).of_summandIsometries b hb

set_option maxHeartbeats 750000 in
/-- For normalized unitary induction with imaginary exponent it suffices to
identify the regular character as a sum of irreducible unitary characters. -/
theorem ParabolicPair.isOrthogonalSumOf_of_regularCharacterSum (Q : ParabolicPair R)
    {δ : HilbertRepresentation.{v,i} Q.zeroLeviSubgroup} {ν : Q.ComplexDual}
    (hR : R.IsConnectedRealPoints) (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (hi : δ.IsIrreducible) (hu : δ.IsUnitary) (hν : ∀ H, (ν H).re = 0)
    (htu : ∀ a, (τ a).IsUnitary) (hti : ∀ a, (τ a).IsIrreducible)
    (h : HasRegularCharacterSum R μ (Q.normalizedInduction δ ν) τ) :
    (Q.normalizedInduction δ ν).IsOrthogonalSumOf τ := by
  have hI := connectedRealPointsInnerType A G R hR
  have hM := Q.zeroLevi_isInnerType_of_leviGroup (langlandsDecomposition A G R Q hI).2.2.1
  obtain ⟨n, σ, hd⟩ := Q.exists_isOrthogonalSumOf_normalizedInduction δ ν hI hi hu hν
  refine h.isOrthogonalSumOf hR h₀ hs ?_ (Q.isUnitary_normalizedInduction δ ν hI hu hν) hd htu hti
  have ha := Q.zeroLevi.isAdmissible_of_isIrreducible_isUnitary δ hi hu
  have hb := (irreducibleTraceClass A Q.zeroLeviSubgroup Q.zeroLevi δ hM hi ha).1
  let e := R.fullSliceEquiv h₀
  let : (μ.map e).IsHaarMeasure := e.isHaarMeasure_map μ
  exact (globalCharacter A G R hI _ 1 (Q.isAdmissible_normalizedInduction δ ν ha)
    (Q.hasKTypeMultiplicityBound_normalizedInduction δ ν 1 hb) (μ.map e) μ).1

end Langlands.RealReductive
