import Langlands.Covering.KazhdanPatterson.KPJointEqualModulus
import Langlands.Covering.KazhdanPatterson.KPJointSplitRestriction

/-! # Propagation of signed cancellation over all infinite places -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
open scoped Classical Matrix.Norms.Operator NNReal Pointwise
namespace Langlands.KazhdanPatterson.KPArchRadial
open BaseChange JacquetLanglands TraceFormula QuotientIntegration KTheory NumberField Global Function Set
open _root_.MeasureTheory _root_.MeasureTheory.Measure
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
attribute [local instance] trivialCoefficientAction

private theorem integral_compact_average {Q G T : Type} [TopologicalSpace Q] [T2Space Q]
    [MeasurableSpace Q] [BorelSpace Q] [SecondCountableTopology Q]
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [TopologicalSpace T] [T2Space T] [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
    {μ : Measure Q} [SigmaFinite μ] [IsFiniteMeasureOnCompacts μ]
    (α : Measure T) [SigmaFinite α] [IsFiniteMeasureOnCompacts α]
    {p : Q → G} (hp : IsProperMap p) {z : T → G} (hz : Continuous z)
    {f : G → ℂ} (hf : Continuous f) (hs : HasCompactSupport f)
    (h : ∀ t, (∫ q, f (z t * p q) ∂μ) = 0) {S : Set T} (hS : IsCompact S) :
    (∫ q, ∫ t in S, f (z t * p q) ∂α ∂μ) = 0 := by
  let F : Q × T → ℂ := fun w => f (z w.2 * p w.1)
  have hc : Continuous F := hf.comp ((hz.comp continuous_snd).mul (hp.continuous.comp continuous_fst))
  have hi : Integrable F (μ.prod (α.restrict S)) := by
    rw [← Measure.restrict_univ (μ := μ), Measure.prod_restrict]
    apply IntegrableOn.of_inter_support (MeasurableSet.univ.prod hS.measurableSet)
    have hK := hp.isCompact_preimage ((hS.image hz.inv).mul hs.isCompact)
    refine (hc.continuousOn.integrableOn_compact (hK.prod hS)).mono_set ?_
    rintro ⟨q,t⟩ ⟨⟨_,ht⟩,hm⟩
    exact ⟨⟨_,mem_image_of_mem _ ht,_,subset_tsupport f hm,inv_mul_cancel_left (z t) (p q)⟩,ht⟩
  rw [integral_integral_swap hi]
  simp only [h,integral_zero]

variable {K : Type} [Field K] [NumberField K]
local notation "I" => NumberField.InfinitePlace K
local notation "L" => fun v : I => GeneralLinear 2 (KTheory.placeCompletion K (.inr v))
local notation "G" => (∀ v : I, (L) v)
local notation "B" => fun x v => baseChange K (KTheory.placeCompletion K (.inr v)) 2 x
local notation "Q" => fun x v => LeftQuotient (glCentralizer ((B) x v))

/-- Vanishing of the joint infinite orbital integral for arbitrary regular
right-invariant measures on the local centralizer quotients. -/
def VanishesOnArchOrbit (x : GeneralLinear 2 K) (a : G → ℂ) : Prop :=
  ∀ η : (∀ v : I, Measure ((Q) x v)), (∀ v, (η v).Regular) →
    (∀ v g, MeasurePreserving (rightTranslate _ g) (η v) (η v)) →
    (∫ q, a (fun v => linearOrbit x v (q v)) ∂Measure.pi η) = 0

variable {𝕜 : Type} [RCLike 𝕜] (P : ArchimedeanPlaceModel K 𝕜)
  [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
  (μ : Measure (InfiniteAdelicGL K 2)) [μ.IsHaarMeasure]
  [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]
  (s : KPSplitPair K)
  (h : let t := s.tests K (factors P)
       placeMass P μ (unitaryLaw P) t.1 + s.coeff * placeMass P μ (unitaryLaw P) t.2 = 0)
local notation "A" => signedJointSource P μ s

include h in
theorem signed_vanishes_translate {x : GeneralLinear 2 K} (hr : IsRegularSemisimple x)
    (hx : HasEqualModulusSplit (modelIso P ((B) x P.place))) (t : ℝ≥0ˣ) :
    VanishesOnArchOrbit x (splitTranslate A t) := by
  intro η hrη hi
  have ht : ∀ v : I, T2Space ((Q) x v) := fun v => (orbitQuotient_topology x v).1
  have hc : ∀ v : I, SecondCountableTopology ((Q) x v) := fun v => (orbitQuotient_topology x v).2.1
  have hs : ∀ v : I, SigmaCompactSpace ((Q) x v) := fun v => (orbitQuotient_topology x v).2.2
  have hm : ∀ v, (η v).Regular := hrη
  have hn : ∀ v : I, Nonempty ((Q) x v) := fun v => ⟨leftQuotientMap _ 1⟩
  let : MeasurableSpace 𝕜 := borel _
  have : BorelSpace 𝕜 := ⟨rfl⟩
  let ν : Measure 𝕜 := Measure.addHaar
  let u : I → ℂ := fun v => if v = P.place then 0 else 1
  have hf := (signedJointSource_spherical P μ s).splitTranslate t
  have hp (v : I) := (proper_linearOrbit x v (n := 1) (by rwa [pow_one])).1
  have he := integral_weightedEval_eq η hp hp (w := fun _ _ => 1) (u := fun v _ => u v)
    (fun _ => continuous_const) (fun _ => continuous_const) hf.1 hf.2.1 (by
      intro v y
      by_cases hv : v = P.place
      · subst v
        simpa [u] using signed_equalModulus_orbit P ν μ s h t y x hx (η P.place) (hi P.place)
      · simp [u,hv])
  have hu : ∏ v : I, u v = 0 := Finset.prod_eq_zero (Finset.mem_univ P.place) (by simp [u])
  simpa only [weightedEval, Finset.prod_const_one, one_mul, hu, zero_mul, integral_zero] using he

variable [MeasurableSpace ℝ≥0ˣ] [BorelSpace ℝ≥0ˣ] (α : Measure ℝ≥0ˣ) [IsLocallyFiniteMeasure α]

variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  {C : KPTraceCoverData hζ 2 c} {he : Even n} {T : ∀ v : NumberField.InfinitePlace K, MatchingOperator v C he}

omit [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)] in
theorem VanishesOnArchOrbit.splitSource {a : G → ℂ} (ha : IsJointSphericalTest a)
    {x : GeneralLinear 2 K} (hr : IsRegularSemisimple x)
    (hT : ∀ v, MatchesSplitScalar (T v)) (hz : ∀ t, VanishesOnArchOrbit x (splitTranslate a t)) :
    VanishesOnArchOrbit x (kpJointSplitSource α a) := by
  intro η hrη hi
  have ht : ∀ v : I, T2Space ((Q) x v) := fun v => (orbitQuotient_topology x v).1
  have hc : ∀ v : I, SecondCountableTopology ((Q) x v) := fun v => (orbitQuotient_topology x v).2.1
  have hs : ∀ v : I, SigmaCompactSpace ((Q) x v) := fun v => (orbitQuotient_topology x v).2.2
  have hm : ∀ v, (η v).Regular := hrη
  let p := fun q : ∀ v : I, (Q) x v => fun v => linearOrbit x v (q v)
  have hp : IsProperMap p := IsProperMap.pi_map fun v =>
    (proper_linearOrbit x v (n := 1) (by rwa [pow_one])).1
  obtain ⟨S,hS,hX,_⟩ := compact_restriction α ha.2.1 hT ((B) x) 1
  have hS' (q : ∀ v : I, (Q) x v) : kpJointSplitSource α a (p q) =
      kpJointSplitSource (α.restrict S) a (p q) := by
    let g := fun v => Quotient.out (q v)
    have heq : p q = g⁻¹ * (B) x * g := by
      funext v
      exact (congrArg (linearOrbit x v) (Quotient.out_eq (q v))).symm
    rw [heq,hX]
  refine (integral_congr_ae (ae_of_all _ hS')).trans ?_
  have : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  exact integral_compact_average (μ := Measure.pi η) α hp continuous_splitTuple ha.1 ha.2.1
    (fun t => hz t η hrη hi) hS

include h in
theorem signed_vanishes_splitSource {x : GeneralLinear 2 K} (hr : IsRegularSemisimple x)
    (hx : HasEqualModulusSplit (modelIso P ((B) x P.place))) (hT : ∀ v, MatchesSplitScalar (T v)) :
    VanishesOnArchOrbit x (kpJointSplitSource α A) :=
  VanishesOnArchOrbit.splitSource α (signedJointSource_spherical P μ s) hr hT
    (signed_vanishes_translate P μ s h hr hx)

end Langlands.KazhdanPatterson.KPArchRadial
