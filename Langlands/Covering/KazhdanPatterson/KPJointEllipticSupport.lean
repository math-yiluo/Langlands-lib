import Langlands.Covering.KazhdanPatterson.KPJointRegularVanish

/-! # Local support of the elliptic contribution for signed tests -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global KTheory KPArchRadial GeneralLinearGroupPoints NumberField
open scoped Classical CompactlySupported NNReal Matrix.Norms.Operator
open private model_regular_trace from Langlands.Covering.KazhdanPatterson.KPJointEqualModulus
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]
  (p : ArchimedeanPlaceModel K 𝕜)
local notation "H" => AdelicGL.determinantNormOne K 2
local notation "L" => KTheory.placeCompletion K (.inr p.place)
local notation "B" => baseChange K L 2
local notation "ι" => fun a : K => p.ringEquiv (algebraMap K L a)

/-- Parameters that remain nonsquare in the distinguished archimedean field. -/
def locallyEllipticParameters (F : C_c(↥H, ℂ)) : Finset Kˣ :=
  (ellipticParameters F).filter fun a => ¬ IsSquare ((ι) a)

theorem locallyEllipticParameters_complex (q : ArchimedeanPlaceModel K ℂ) (F : C_c(↥H, ℂ)) :
    locallyEllipticParameters q F = ∅ := by
  refine Finset.eq_empty_of_forall_notMem (fun a ha => (Finset.mem_filter.mp ha).2 ?_)
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq
    (q.ringEquiv (algebraMap K (KTheory.placeCompletion K (.inr q.place)) (a : K))) zero_lt_two
  exact ⟨r,by rw [← sq]; exact hr.symm⟩

theorem locallyEllipticParameters_real (q : ArchimedeanPlaceModel K ℝ) (F : C_c(↥H, ℂ)) :
    locallyEllipticParameters q F = (ellipticParameters F).filter fun a : Kˣ =>
      q.ringEquiv (algebraMap K (KTheory.placeCompletion K (.inr q.place)) (a : K)) < 0 := by
  ext a
  simp only [locallyEllipticParameters, Finset.mem_filter, Real.isSquare_iff, not_le]

theorem model_equalModulus_of_square {x : RationalGL K 2} (hx : IsRegularSemisimple x)
    (ht : x.val.trace = 0) {a : Kˣ} (ha : ConjClasses.mk x = traceZeroClass a)
    (hs : IsSquare ((ι) a)) : HasEqualModulusSplit (modelIso p (B x)) := by
  have h : -GeneralLinear.determinant x = a :=
    traceZeroClass_injective ((mk_traceZeroClass hx ht).symm.trans ha)
  have hd : (modelIso p (B x)).val.det = -((ι) a) := by
    rw [modelIso_apply]
    let i : K →+* InfinitePlace.Completion p.place := algebraMap K L
    change (p.ringEquiv.toRingHom.mapMatrix (i.mapMatrix x.val)).det = _
    rw [← RingHom.map_det, ← RingHom.map_det, ← h]
    change p.ringEquiv (i x.val.det) = -p.ringEquiv (i (-x.val.det))
    rw [map_neg, map_neg, neg_neg]
  obtain ⟨hr,ht'⟩ := model_regular_trace p hx ht
  obtain ⟨r,hr'⟩ := hs
  apply HasSplitPower.equalModulus _ ht'
  apply hasSplitPower_of_sqrt (by rwa [pow_one]) (2 * r)
  rw [ht', hd, hr']
  ring

private local instance : SecondCountableTopology (AdelicGL K 2) := (kpTrace_adelic_topology K 2).2.2.1
private local instance : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
private local instance : LocallyCompactSpace H := (kpTrace_adelic_topology K 2).2.2.2
variable [MeasurableSpace (AdelicGL.determinantNormOne K 2)] [BorelSpace (AdelicGL.determinantNormOne K 2)]
    (μ : Measure (AdelicGL.determinantNormOne K 2)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
    (θ : Measure (InfiniteAdelicGL K 2)) [θ.IsHaarMeasure]
    [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]
    (s : KPSplitPair K)
    [MeasurableSpace ℝ≥0ˣ] [BorelSpace ℝ≥0ˣ] (α : Measure ℝ≥0ˣ) [IsLocallyFiniteMeasure α]
    {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
    {C : KPTraceCoverData hζ 2 c} {he : Even n} {T : ∀ v : NumberField.InfinitePlace K, MatchingOperator v C he}
    {F : C_c(↥(AdelicGL.determinantNormOne K 2), ℂ)}

theorem sum_ellipticSingularRoots_signed
    (h : let t := s.tests K (factors p)
         placeMass p θ (unitaryLaw p) t.1 + s.coeff * placeMass p θ (unitaryLaw p) t.2 = 0)
    (hT : ∀ v, MatchesSplitScalar (T v))
    (hf : HasArchFactor F (kpJointSplitSource α (signedJointSource p θ s))) :
    ∑ d ∈ ellipticSingularRoots F n, ordinaryRegularTerm F μ d =
      ∑ a ∈ locallyEllipticParameters p F, ordinaryRegularTerm F μ (traceZeroClass a) := by
  rw [sum_ellipticSingularRoots hζ, ite_eq_left he]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha hn => ?_
  have hs : IsSquare ((ι) a) := of_not_not fun hns => hn (Finset.mem_filter.mpr ⟨ha,hns⟩)
  have hm : traceZeroClass a ∈ ellipticSingularRoots F n := by
    rw [ellipticSingularRoots_eq_image hζ he]
    exact Finset.mem_image_of_mem _ ha
  refine hf.ellipticTerm_zero hζ hm (fun x hx ht hxa => ?_)
  exact signed_vanishes_splitSource p θ s h α hx (model_equalModulus_of_square p hx ht hxa hs) hT

end Langlands.KazhdanPatterson.RankTwoMoments
