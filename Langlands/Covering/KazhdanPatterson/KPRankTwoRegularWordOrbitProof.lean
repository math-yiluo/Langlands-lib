import Langlands.Covering.KazhdanPatterson.KPRankTwoRegularWordOrbitStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoRegularPowerOrbitProof
import Langlands.Covering.KazhdanPatterson.KPLabelConvolutionWordProof
import Langlands.Covering.KazhdanPatterson.KPSphericalOrbitalTransfer

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global KTheory BaseChange JacquetLanglands KPArchRadial RankTwoMoments
open TraceFormula GlobalClassFieldTheory.Reciprocity IsDedekindDomain KPTraceCoverData
open NumberField hiding FinitePlace InfinitePlace
open scoped NNReal Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

private theorem normalized_balance {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
    [MeasurableSpace ℝ≥0ˣ] [BorelSpace ℝ≥0ˣ] (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
    {f : ∀ v : FinitePlace K, GeneralLinear 2 (KTheory.placeCompletion K (.inl v)) → ℂ}
    {u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ}
    (h : kpJointFiniteData C f u) :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    haveI := C.datum.adelic_isTopologicalGroup C.levels
    let Γ := kpPureArchimedeanSubgroup C.datum
    let hr := (by decide : (2 : ℕ) ≠ 0)
    let d := kpTraceCoverSplit C.datum C.levels C.proj hr (fun b => Subtype.ext b.property)
    ∀ (b : Γ → ℂ) (k : C.datum.cocycle.Extension → ℂ),
      (∀ (g : Γ) (y : kpFiniteAdelicCover C.datum),
        k (g.val * y.val) = b g * finiteCoverTensor C.datum C.ε.val⁻¹ u y) →
    let a := kpArchRegularPullback C b ∘ (infiniteCoordinates K 2).symm
    let F := kpTraceNormalizedSplit (kpTraceNormSplit hr).symm α 1 (kpJointFullLinearTest a f)
    let U := kpTraceNormalizedSplit d α (n : ℂ) k
    KPRegularOrbitBalance C (kpJointSplitSource α a) f u F U := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  have := C.datum.adelic_isTopologicalGroup C.levels
  intro Γ hr d b k hk a F U
  obtain ⟨z,hc,hz,hd⟩ := exists_kpJointSplitLift C
  let A := kpJointSplitSource α a
  let B := fun y => ∫ t, b (z (t ^ n) * kpArchAssembly C.datum y) ∂α
  have hpair : kpJointFactoredPair C.datum hr C.ε.val A B f u F U :=
    (kpRankTwoRegularPowerOrbit K n hζ C z hc hz hd α f u h b k hk).1
  intro x hx
  obtain ⟨s,hs,horb⟩ := (kpArchRegularSplit K n hζ C z hc hz).2 x hx
  have hstar := hs.choose_spec
  let I := NumberField.InfinitePlace K
  let β := fun w => baseChange K (KTheory.placeCompletion K w) 2 x
  let Q := ∀ v : I, OrbitCoordinate x (.inr v)
  let a₀ := fun t : Q => A (fun v => twistedOrbitFunction (MonoidHom.id _) (β (.inr v)) id (t v))
  let d₀ := fun t : Q => B (fun v => kpJointConjugate (C.datum.localCocycle (.inr v)) (β (.inr v))
    (hs.choose (.inr v)) (t v))
  let w := fun y : GeneralLinear 2 K => ∏ v : I, (kpTracePlaceWeyl y (.inr v) : ℂ)
  have point (t : Q) : w x * a₀ t = w (x ^ n) * d₀ t := by
    refine (horb α b t).trans ?_
    apply congrArg (_ * ·)
    apply integral_congr_ae
    filter_upwards with r
    apply congrArg (fun y => b (z (r ^ n) * y))
    apply congrArg (kpArchAssembly C.datum)
    funext v
    rw [starOrbit_out, kpJointConjugate, hstar.2.1]
    rfl
  have hw (ν : ∀ v : I, Measure (OrbitCoordinate x (.inr v))) (l : Q → ℂ) :
      infiniteOrbitFactor x ν (fun q => l q * a₀ q) =
        infiniteOrbitFactor (x ^ n) ν (fun q => l q * d₀ q) := by
    unfold infiniteOrbitFactor
    rw [← integral_const_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    exact (mul_left_comm _ _ _).trans ((congrArg (l t * ·) (point t)).trans (mul_left_comm _ _ _))
  obtain ⟨S₀,hS₀⟩ := jointPowerComparison_of_factored C.datum C.rationalLift
    (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 C.hc C.ρ C.hJ C.s C.hs C.hcoeff C.hTor)
    hr C.levels C.proj (fun t => Subtype.ext t.property) (kpRegular_of_regular_pow hx) hx
    (kpTrace_good_power C hx) hs.choose hstar.1 hpair (by
      intro ν _ _
      rw [← integral_const_mul, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall point))
    (fun v => kpTraceFiniteMatch.to_place C v (h.1 v) hx (hstar.2.2 v))
  refine ⟨s,hs,S₀,fun S hS η e => ?_⟩
  have hc' := hS₀ S hS
  unfold JointPowerComparison at hc'
  refine ⟨?_,?_,?_⟩
  · have hp := Finset.prod_congr (s₁ := Finset.univ) rfl fun v : S => fun _ =>
      hc'.finite_eq v.val v.property (e.ρ v) (e.finite v)
    rw [e.eval _ hc'.regular hc'.support _ _ _ hc'.linear,
      e.eval _ hc'.regular' hc'.support' _ _ _ hc'.cover, hp, hc'.infinite_eq e.ν e.infinite]
  · intro v W l hW
    refine (hc'.infinite_difference e.eval e.finite v hW).trans ?_
    have he := hw e.ν (fun q => (l (q v) : ℂ))
    exact (congrArg (fun d => d * _ * e.c) (sub_eq_zero.mpr he)).trans (by rw [zero_mul, zero_mul])
  · intro β' a' f' u' v W l hW
    exact hc'.finite_difference e.eval e.infinite e.finite v hW

private theorem jointCoordinates_eq (K : Type) [Field K] [NumberField K] :
    jointCoordinates K = infiniteCoordinates K 2 := by
  apply ContinuousMulEquiv.ext
  intro g
  funext v
  apply Units.ext
  ext i j
  rfl

/-- Word insertion preserves the regular orbital identities, including the
cancellation of common infinite-place weights. -/
theorem kpRankTwoRegularWordOrbit : KPRankTwoRegularWordOrbitStatement := by
  intro K _ _ n _ hζ C Γ hr d _ _ α _ V hv τ Fv f u hm t b k hk hK hg he W G S tG tg t₂ ms bs
    μw hμw ϖ j U hU T L l k' f' u' a
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  have := C.datum.adelic_isTopologicalGroup C.levels
  have hm' : kpJointFiniteData C f' u' :=
    jointStandardWord.matching C hv μw hμw l kpSphericalOrbitalTransfer f u hm
  have hk' : ∀ (g : Γ) (y : kpFiniteAdelicCover C.datum),
      k' (g.val * y.val) = b g * finiteCoverTensor C.datum C.ε.val⁻¹ u' y :=
    (kpLabelConvolutionWord K n hζ C V hv u (fun v a x => by
      simpa only [Units.val_inv_eq_inv_val] using (hm v).1 a x) b k hk hK hg he μw U hU T l).2.2.2.1
  dsimp only [a]
  rw [jointCoordinates_eq]
  exact normalized_balance C α hm' b k' hk'

end Langlands.KazhdanPatterson
