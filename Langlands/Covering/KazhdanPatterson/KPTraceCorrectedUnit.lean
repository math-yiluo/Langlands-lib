import Langlands.Covering.KazhdanPatterson.KPTraceCoverChange
import Langlands.Covering.KazhdanPatterson.KPTraceCorrectedPlaces

/-! # The spherical unit in corrected outside coordinates -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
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

local notation "J" => C.traceLocalEquiv v
local notation "T" => (σ).Extension

/-- Express an automorphism of the twisted local cover in the corresponding
restricted product coordinate. -/
def localCoverChange (e : T ≃* T) : B ≃* B := (J).symm.trans (e.trans J)

theorem localCoverChange_apply (e : T ≃* T) (x : T) :
    C.localCoverChange v e (J x) = J (e x) := by
  rw [localCoverChange, MulEquiv.trans_apply, MulEquiv.symm_apply_apply, MulEquiv.trans_apply]

theorem localCoverChange_spec {e : T ≃* T} (he : PreservesPowerCoordinates σ e) :
    kpTraceCoverChange ((D).localCocycle w) (C.localCoverChange v e) :=
  he.transport J (WeilHilbertSymbol.kpTraceTwistedEquiv_right hζ c C.hc C.ρ C.hJ C.s C.hs v)

/-- Pull back the scaled unit by the inverse coordinate change. -/
def correctedCoverUnit [MeasurableSpace (Subgroup.center B)] (p : Measure (Subgroup.center B))
    (e : T ≃* T) : B → ℂ := C.scaledCoverUnit v p ∘ (C.localCoverChange v e).symm

variable (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
local notation "S" => C.tameSplit v hv

theorem correctedCoverUnit_trivial [MeasurableSpace (Subgroup.center B)] (p : Measure (Subgroup.center B))
    {Ω : Z →* ℂˣ} {δ : T →* rootsOfUnity n F} (hδ : IsLevelCorrection σ S ε (Ωᵥ Ω) δ)
    (ht : δ = 1) : C.correctedCoverUnit v p hδ.equiv = C.scaledCoverUnit v p := by
  have hid (x : T) : hδ.equiv x = x := by
    change inl σ (δ x) * x = x
    rw [ht, MonoidHom.one_apply, map_one, one_mul]
  funext x
  apply congrArg (C.scaledCoverUnit v p)
  apply (C.localCoverChange v hδ.equiv).symm_apply_eq.mpr
  rw [localCoverChange, MulEquiv.trans_apply, MulEquiv.trans_apply, hid, MulEquiv.apply_symm_apply]

private theorem conj_homeo {X Y : Type} [Group X] [Group Y] [TopologicalSpace X] [TopologicalSpace Y]
    (f : X ≃* Y) (hf : IsHomeomorph f.symm) (g : X ≃* X) (hg : IsHomeomorph g) :
    IsHomeomorph (f.symm.trans (g.trans f)) := by
  let j₀ : Y ≃ₜ X := ⟨f.symm.toEquiv,hf.continuous,f.symm.toEquiv.continuous_symm_iff.mpr hf.isOpenMap⟩
  exact j₀.symm.isHomeomorph.comp (hg.comp j₀.isHomeomorph)

theorem localCoverChange_homeo {Ω : Z →* ℂˣ} {δ : T →* rootsOfUnity n F}
    (hδ : IsLevelCorrection σ S ε (Ωᵥ Ω) δ) :
    letI := C.topology
    IsHomeomorph (C.localCoverChange v hδ.equiv) := by
  let := C.topology
  let := (S).topology
  exact conj_homeo J (C.isHomeomorph_twisted v S) hδ.equiv hδ.homeomorph

theorem localTest_corrected [MeasurableSpace (Subgroup.center G)] [MeasurableSpace (Subgroup.center B)]
    (m : Measure (Subgroup.center G)) (p : Measure (Subgroup.center B))
    {Ω : Z →* ℂˣ} {δ : T →* rootsOfUnity n F} (hδ : IsLevelCorrection σ S ε (Ωᵥ Ω) δ) :
    C.LocalTest w (scaledLinearUnit v m) (C.correctedCoverUnit v p hδ.equiv) := by
  let := C.topology
  let := (S).topology
  let a := C.localCoverChange v hδ.equiv
  have he := C.localCoverChange_spec v hδ.preserves
  have hc : IsHomeomorph a := C.localCoverChange_homeo v hv hδ
  let b : B ≃ₜ B := ⟨a.toEquiv,hc.continuous,a.toEquiv.continuous_symm_iff.mpr hc.isOpenMap⟩
  have h : C.LocalTest w (scaledLinearUnit v m) (C.scaledCoverUnit v p) := C.localTest_smul w hv _ _
  refine ⟨h.1,h.2.1,h.2.2.1.comp b.symm.continuous,h.2.2.2.1.comp_homeomorph b.symm,?_⟩
  intro z x
  rw [correctedCoverUnit, Function.comp_apply, map_mul, he.symm.2]
  exact h.2.2.2.2 z _

theorem correctedCoverUnit_left [MeasurableSpace (Subgroup.center B)] (p : Measure (Subgroup.center B))
    (e : T ≃* T) (k : T) (hk : k ∈ (S).lift.range) (x : B) :
    C.correctedCoverUnit v p e (J (e k) * x) = C.correctedCoverUnit v p e x := by
  rw [correctedCoverUnit, ← C.localCoverChange_apply, Function.comp_apply, map_mul,
    MulEquiv.symm_apply_apply, Function.comp_apply]
  unfold scaledCoverUnit
  rw [Pi.smul_apply, Pi.smul_apply, (C.tail_level w hv).left ((D).localCocycle w).inl_mem_center
    _ ((C.traceLocalEquiv_level v hv k).mpr hk)]

private theorem centre_right_invariant {X : Type} [Group X] [MeasurableSpace (Subgroup.center X)]
    (ν : Measure (Subgroup.center X)) [ν.IsMulLeftInvariant] : ν.IsMulRightInvariant := by
  constructor
  intro x
  have he : (fun y : Subgroup.center X => y * x) = fun y => x * y :=
    funext fun y => Subtype.ext (Subgroup.mem_center_iff.mp x.property y.val)
  rw [he, map_mul_left_eq_self]

theorem correctedSphericalPair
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
    ∀ {δ : T →* rootsOfUnity n F} (hδ : IsLevelCorrection σ S ε (Ωᵥ Ω) δ),
    C.SphericalPair v hv (centerAverage m ξ (scaledLinearUnit v m))
      (centerAverage p η (C.correctedCoverUnit v p hδ.equiv) ∘ C.localCoverChange v hδ.equiv) := by
  let := C.topology
  let := C.group
  intro _ _ _ _ _ χ Ω h ξ η hξ hη hl δ hδ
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
  let a := C.localCoverChange v hδ.equiv
  have ha := C.localCoverChange_spec v hδ.preserves
  let η' := η.comp (Subgroup.centerCongr a).toMonoidHom
  let Ω' := (Ωᵥ Ω).comp (Subgroup.centerCongr hδ.equiv).toMonoidHom
  have hη' : η'.comp (Subgroup.centerCongr J).toMonoidHom = Ω' := by
    ext1 z
    change η (Subgroup.centerCongr a (Subgroup.centerCongr J z)) = Ωᵥ Ω (Subgroup.centerCongr hδ.equiv z)
    refine Eq.trans ?_ (MonoidHom.ext_iff.mp hη (Subgroup.centerCongr hδ.equiv z))
    exact congrArg η (Subtype.ext (C.localCoverChange_apply v hδ.equiv z.val))
  have hcoef := h.finite_coefficient hζ c C.hc C.ρ C.hJ C.s C.hs v C.ε.property
  have hε' (b : rootsOfUnity n K) : η' ⟨inl ((D).localCocycle w) b,
      ((D).localCocycle w).inl_mem_center b⟩ = C.ε.val b :=
    (congrArg η (Subtype.ext (ha.2 b))).trans (hε b)
  have ht (z : Subgroup.center B) (hz : z.val ∈ (D).liftedLevel w) : η' z = 1 := by
    obtain ⟨y,rfl⟩ := (Subgroup.centerCongr J).surjective z
    exact (MonoidHom.ext_iff.mp hη' y).trans (hδ.unramified hcoef y ((C.traceLocalEquiv_level v hv _).mp hz))
  have hav : centerAverage p η (C.correctedCoverUnit v p hδ.equiv) ∘ a =
      centerAverage p η' (C.scaledCoverUnit v p) := by
    refine ha.average p η hε ?_
    intro b x
    unfold scaledCoverUnit
    rw [Pi.smul_apply, Pi.smul_apply, kpTraceTailUnit_genuine, smul_eq_mul, smul_eq_mul, mul_left_comm]
  rw [hav]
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
  obtain ⟨_,hg,_⟩ := kpTraceTailUnit_scale D C.ε.val w hv p η' (C.proj w) ho hc hε' ht
  unfold scaledLinearUnit scaledCoverUnit
  have he := kpTrace_centerAverage_rescale m (kpTraceUnitScale m U) ξ (kpTraceLinearTailUnit w)
  rw [kpTrace_centerAverage_rescale p]
  refine (congrArg (fun t => C.SphericalPair v hv t _) he).mpr ?_
  have := centre_right_invariant m
  have := centre_right_invariant p
  let e := scalarCenterContinuousEquiv (R := F) (Nat.succ_pos r)
  let ω := ξ.comp e.toMonoidHom
  refine ⟨ω, Ω', ?_, hδ.unramified hcoef, ?_, ?_, ?_⟩
  · intro b
    exact (congrArg (Ωᵥ Ω) (Subtype.ext (hδ.preserves.coeff b))).trans (hcoef b)
  · intro z
    exact (congrArg (Ωᵥ Ω) (Subtype.ext (hδ.preserves.scalar z))).trans
      ((h.finite_power hζ c C.hc C.ρ C.hJ C.s C.hs v z
        (scalarPowerLift_mem_center σ n (kpFinitePlace_rootsOfUnity_pow v) z)).trans (hξ z).symm)
  · have hlv := kpTraceLinearTailUnit_level (Nat.succ_ne_zero r) w _ ξ hf
    dsimp only at hlv
    rw (config := {occs := .pos [1]}) [kpNumberFieldIntegralRings_finite_eq v] at hlv
    exact hlv.spherical scalar e.toMulEquiv (fun _ => rfl) ξ ω (fun _ => rfl) (centerAverage_mul (kpTraceUnitScale m U • m) ξ (kpTraceLinearTailUnit w))
  · have hcov := kpTraceTailUnit_level D (Nat.succ_ne_zero r) C.ε.val w hv _ η' hg
    exact hcov.spherical_average _ η' J (C.tameSplit v hv).lift.range
      (C.traceLocalEquiv_level v hv) Ω' hη'

end KPTraceCoverData
end Langlands.KazhdanPatterson
