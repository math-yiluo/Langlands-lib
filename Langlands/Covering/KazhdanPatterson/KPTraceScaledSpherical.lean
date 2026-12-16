import Langlands.Covering.KazhdanPatterson.KPTraceTameTransfer
import Langlands.Covering.KazhdanPatterson.KPTraceTensorMatching

/-! # Normalized spherical units outside the selected places -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory MeasureTheory.Measure GeneralLinear KTheory
namespace KPTraceCoverData
set_option maxRecDepth 7000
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
local notation "I" => GeneralLinearGroup.integralSubgroup (Fin (r+1)) (FML.ringOfIntegers F)
local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "ε" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property

/-- A pair of spherical units for compatible local central characters in the
ordinary and twisted coordinates at a tame place. -/
def SphericalPair (hv : w ∈ kpNumberFieldTamePlaces (K := K) n) (f : G → ℂ) (u : B → ℂ) : Prop :=
  let L := (C.tameSplit v hv).lift.range
  ∃ (χ : Fˣ →* ℂˣ) (η : Subgroup.center (σ).Extension →* ℂˣ),
    (∀ a, η ⟨inl σ a, (σ).inl_mem_center a⟩ = (ε).val a) ∧
    (∀ z : Subgroup.center (σ).Extension, z.val ∈ L → η z = 1) ∧
    (∀ z : Fˣ, η ⟨scalarPowerLift σ n z, scalarPowerLift_mem_center σ n
      (kpFinitePlace_rootsOfUnity_pow v) z⟩ = χ z) ∧
    IsSphericalCosetFunction I scalar χ 1 1 f ∧
    IsSphericalCosetFunction L (Subgroup.center (σ).Extension).subtype η 1 1 (u ∘ C.traceLocalEquiv v)

private theorem centre_right_invariant {X : Type} [Group X] [MeasurableSpace (Subgroup.center X)]
    (ν : Measure (Subgroup.center X)) [ν.IsMulLeftInvariant] : ν.IsMulRightInvariant := by
  constructor
  intro x
  have he : (fun y : Subgroup.center X => y * x) = fun y => x * y :=
    funext fun y => Subtype.ext (Subgroup.mem_center_iff.mp x.property y.val)
  rw [he, map_mul_left_eq_self]

theorem scaledSphericalPair (hv : w ∈ kpNumberFieldTamePlaces (K := K) n)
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
    C.SphericalPair v hv (centerAverage m ξ (scaledLinearUnit v m))
      (centerAverage p η (C.scaledCoverUnit v p)) := by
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
  obtain ⟨_,hf,_⟩ := @kpTraceLinearTailUnit_scale K _ _ (r+1) w ht2 _ hbor m hm ξ ho hc hl
  obtain ⟨_,hg,_⟩ := kpTraceTailUnit_scale D C.ε.val w hv p η (C.proj w) ho hc hε ht
  unfold scaledLinearUnit scaledCoverUnit
  have he := kpTrace_centerAverage_rescale m (kpTraceUnitScale m U) ξ (kpTraceLinearTailUnit w)
  rw [kpTrace_centerAverage_rescale p]
  refine (congrArg (fun t => C.SphericalPair v hv t _) he).mpr ?_
  have := centre_right_invariant m
  have := centre_right_invariant p
  let e := scalarCenterContinuousEquiv (R := F) (Nat.succ_pos r)
  let ω := ξ.comp e.toMonoidHom
  refine ⟨ω, Ωᵥ Ω, h.finite_coefficient hζ c C.hc C.ρ C.hJ C.s C.hs v C.ε.property, ?_,
    fun z => (h.finite_power hζ c C.hc C.ρ C.hJ C.s C.hs v z _).trans (hξ z).symm, ?_, ?_⟩
  · intro z hz
    rw [← hη]
    exact ht _ ((C.traceLocalEquiv_level v hv z.val).mpr hz)
  · have hlv := kpTraceLinearTailUnit_level (Nat.succ_ne_zero r) w _ ξ hf
    dsimp only at hlv
    rw (config := {occs := .pos [1]}) [kpNumberFieldIntegralRings_finite_eq v] at hlv
    exact hlv.spherical scalar e.toMulEquiv (fun _ => rfl) ξ ω (fun _ => rfl) (centerAverage_mul (kpTraceUnitScale m U • m) ξ (kpTraceLinearTailUnit w))
  · have hcov := kpTraceTailUnit_level D (Nat.succ_ne_zero r) C.ε.val w hv _ η hg
    exact hcov.spherical_average _ η (j).symm (C.tameSplit v hv).lift.range
      (C.traceLocalEquiv_level v hv) (Ωᵥ Ω) hη

end KPTraceCoverData

open _root_.MeasureTheory MeasureTheory.Measure Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical
attribute [local instance] trivialCoefficientAction
namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "V" => KTheory.NumberFieldPlace K
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "I" => fun w => GeneralLinearGroup.integralSubgroup (Fin (r+1)) (O w)
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
local notation "P" => fun w => projection ((D).localCocycle w)
open GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
set_option maxRecDepth 3500
local notation "Z" => Subgroup.center (D).cocycle.Extension
local notation "j" => WeilHilbertSymbol.kpTraceTwistedEquiv hζ c C.hc C.ρ C.hJ C.s C.hs
local notation "Ωᵥ" => kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs

theorem TameOutside.sphericalPair [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    {S : Finset V} {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (ht : C.TameOutside m p ξ η S f u)
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))] [∀ w, (m w).IsHaarMeasure] :
    letI := C.topology
    letI := C.group
    ∀ [∀ w : V, BorelSpace (Subgroup.center (B w))] [∀ w, (p w).IsHaarMeasure],
    ∀ (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ),
    IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω →
    (∀ (v : HeightOneSpectrum (𝓞 K)) z, ξ (.inl v) (scalarCenterContinuousEquiv (Nat.succ_pos r) z) =
      centralIdeleCharacter K χ (kpPlaceIdeleInclusion (.inl v) z)) →
    (∀ v, (η (.inl v)).comp (Subgroup.centerCongr (j v).symm).toMonoidHom = Ωᵥ v Ω) →
    let g := fun w => centerAverage (m w) (ξ w) (f w)
    let k := fun w => centerAverage (p w) (η w) (u w)
    ∀ v : HeightOneSpectrum (𝓞 K), ∀ hv : Sum.inl v ∉ S,
      C.SphericalPair v (ht _ hv).1 (g (.inl v)) (k (.inl v)) := by
  let := C.topology
  let := C.group
  intro _ _ χ Ω hc hξ hη g k v hv
  obtain ⟨hw,hl,hb,hf,hg⟩ := ht _ hv
  obtain ⟨ht₂,hlc,hsc⟩ := kpTrace_place_topology K (r+1) (.inl v)
  obtain ⟨ht₂',hlc',hsc'⟩ := kpTrace_local_cover_topology ((D).localCocycle (.inl v)) (C.proj _)
  change C.SphericalPair v hw (g (.inl v)) (k (.inl v))
  dsimp only [g,k]
  rw [hf,hg]
  exact @scaledSphericalPair K _ _ n r _ hζ c C v hw
    (inferInstanceAs (MeasurableSpace (Subgroup.center ((L) (.inl v)))))
    (inferInstanceAs (BorelSpace (Subgroup.center ((L) (.inl v))))) _
    (m (.inl v)) (p (.inl v)) (inferInstanceAs (m (.inl v)).IsHaarMeasure)
    ht₂' hlc' hsc' _ _ χ Ω hc
    (ξ (.inl v)) (η (.inl v)) (hξ v) (hη v) hl hb

end KPTraceCoverData
end Langlands.KazhdanPatterson
