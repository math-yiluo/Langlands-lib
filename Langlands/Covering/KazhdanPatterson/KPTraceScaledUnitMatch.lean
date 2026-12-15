import Langlands.Covering.KazhdanPatterson.KPTraceTameUnitMatch
import Langlands.Covering.KazhdanPatterson.KPTraceUnitScale
import Langlands.Covering.KazhdanPatterson.KPTraceTensorCharacters

/-! # Matched unit factors for arbitrary central Haar measures -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory MeasureTheory.Measure GeneralLinear KTheory
namespace KPTraceCoverData
set_option maxRecDepth 3000
open NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity Automorphic
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (v : HeightOneSpectrum (𝓞 K))
set_option quotPrecheck false
local notation "F" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "G" => GeneralLinear (r+1) F
local notation "D" => C.datum
local notation "B" => ((D).localCocycle (.inl v)).Extension
local notation "j" => WeilHilbertSymbol.kpTraceTwistedEquiv hζ c C.hc C.ρ C.hJ C.s C.hs v
local notation "Z" => Subgroup.center (D).cocycle.Extension
local notation "Ωᵥ" => kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs v
local notation "w" => (Sum.inl v : KTheory.NumberFieldPlace K)
open NormalizedTwoCocycle.Extension (inl projection)
open scoped NNReal Classical
local notation "U" => GeneralLinearGroup.integralSubgroup (Fin (r+1)) (kpNumberFieldIntegralRings w)
local notation "P" => projection ((D).localCocycle w)

/- The two scaled units are independent of the central characters. -/
/-- The linear unit normalized by the central volume of the integral level. -/
def scaledLinearUnit [MeasurableSpace (Subgroup.center G)] (m : Measure (Subgroup.center G)) : G → ℂ :=
  (kpTraceUnitScale m U : ℂ) • kpTraceLinearTailUnit w

/-- The covering unit normalized by the central volume above the integral level. -/
def scaledCoverUnit [MeasurableSpace (Subgroup.center B)] (p : Measure (Subgroup.center B)) : B → ℂ :=
  (kpTraceUnitScale p ((U).comap P) : ℂ) • kpTraceTailUnit D C.ε.val w

private theorem central_right {X : Type} [Group X] [MeasurableSpace (Subgroup.center X)]
    (ν : Measure (Subgroup.center X)) [ν.IsMulLeftInvariant] : ν.IsMulRightInvariant := by
  constructor
  intro x
  have he : (fun y : Subgroup.center X => y * x) = fun y => x * y :=
    funext fun y => Subtype.ext (Subgroup.mem_center_iff.mp x.property y.val)
  rw [he, map_mul_left_eq_self]

/-- The central volumes fix the two factors independently of the unramified characters. -/
theorem scaledUnitMatch (hu : C.kpTraceTameUnitTransfer) (hv : w ∈ kpNumberFieldTamePlaces (K := K) n)
    [MeasurableSpace (Subgroup.center G)] [BorelSpace (Subgroup.center G)]
    [MeasurableSpace (Subgroup.center B)]
    (m : Measure (Subgroup.center G)) (p : Measure (Subgroup.center B))
    [hm : m.IsHaarMeasure] :
    letI := C.topology
    letI := C.group
    ∀ [T2Space B] [LocallyCompactSpace B] [SecondCountableTopology B]
      [BorelSpace (Subgroup.center B)] [p.IsHaarMeasure],
    ∀ (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ),
    IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω →
    ∀ (ξ : Subgroup.center G →* ℂˣ) (η : Subgroup.center B →* ℂˣ),
    (∀ z, ξ (scalarCenterContinuousEquiv (Nat.succ_pos r) z) =
      centralIdeleCharacter K χ (kpPlaceIdeleInclusion w z)) →
    η.comp (Subgroup.centerCongr (j).symm).toMonoidHom = Ωᵥ Ω →
    (∀ z : Subgroup.center G, z.val ∈ U → ξ z = 1) →
    (∀ z : Subgroup.center B, z.val ∈ (D).liftedLevel w → η z = 1) →
    let a := kpTraceUnitScale m U
    let b := kpTraceUnitScale p ((U).comap P)
    let f := kpTraceLinearTailUnit (r := r+1) w
    let u := kpTraceTailUnit D C.ε.val w
    0 < a ∧ 0 < b ∧ (centerAverage m ξ f 1 = 1 → a = 1) ∧
      (centerAverage p η u 1 = 1 → b = 1) ∧
      kpTraceFiniteMatch C v (centerAverage m ξ (scaledLinearUnit v m)) (centerAverage p η (C.scaledCoverUnit v p)) := by
  let := C.topology
  let := C.group
  intro _ _ _ _ _ χ Ω h ξ η hξ hη hl ht
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := LocalFieldTopology.generalLinear_secondCountableTopology F (r+1)
  have hε (a : rootsOfUnity n K) : η ⟨inl ((D).localCocycle w) a,
      ((D).localCocycle w).inl_mem_center a⟩ = C.ε.val a := by
    rw [← C.kpTrace_twisted_restriction v Ω] at hη
    obtain ⟨z,hz⟩ := (Subgroup.centerCongr (j).symm).surjective
      ⟨inl ((D).localCocycle w) a, ((D).localCocycle w).inl_mem_center a⟩
    have he := MonoidHom.ext_iff.mp hη z
    simp only [kpTraceTwistedCentre, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hz] at he
    refine he.trans (Eq.trans ?_ (h.2.2.2.1 a))
    apply congrArg Ω
    apply Subtype.ext
    rw [RestrictedProductCocycleData.kpTrace_single_val]
    exact (D).localEmbedding_inl w a
  have : T2Space (placeCompletion K w) := inferInstanceAs (T2Space F)
  have ho : IsOpen (U : Set (GeneralLinear (r+1) (placeCompletion K w))) := GeneralLinearGroup.isOpen_integralSubgroup _ _
    (isOpen_kpNumberFieldIntegralRings w)
  have hc : IsCompact (U : Set (GeneralLinear (r+1) (placeCompletion K w))) := GeneralLinearGroup.isCompact_integralSubgroup _ _
    (isCompact_kpNumberFieldIntegralRings_inl v)
  let : MeasurableSpace (Subgroup.center (GeneralLinear (r+1) (placeCompletion K w))) :=
    inferInstanceAs (MeasurableSpace (Subgroup.center G))
  have hbor : BorelSpace (Subgroup.center (GeneralLinear (r+1) (placeCompletion K w))) :=
    inferInstanceAs (BorelSpace (Subgroup.center G))
  have ht2 : T2Space (GeneralLinear (r+1) (placeCompletion K w)) := inferInstanceAs (T2Space G)
  obtain ⟨ha,hf,ha'⟩ := @kpTraceLinearTailUnit_scale K _ _ (r+1) w ht2 _ hbor m hm ξ ho hc hl
  obtain ⟨hb,hg,hb'⟩ := kpTraceTailUnit_scale D C.ε.val w hv p η (C.proj w) ho hc hε ht
  refine ⟨ha,hb,ha',hb',?_⟩
  unfold scaledLinearUnit scaledCoverUnit
  have he := kpTrace_centerAverage_rescale m (kpTraceUnitScale m U) ξ (kpTraceLinearTailUnit w)
  rw [kpTrace_centerAverage_rescale p]
  refine (congrArg (fun t => kpTraceFiniteMatch C v t _) he).mpr ?_
  have := central_right m
  have := central_right p
  exact C.tameUnitMatch v hu hv _ _ χ Ω h ξ η hξ hη hf hg

end KPTraceCoverData
end Langlands.KazhdanPatterson
