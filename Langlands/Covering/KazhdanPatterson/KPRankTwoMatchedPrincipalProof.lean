import Langlands.Covering.KazhdanPatterson.KPRankTwoMatchedPrincipalStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoLinearIrreducibility
import Langlands.Representation.Character.CompositionFactorCharacter
import Langlands.AllFieldBZ.Representation.Classification.IrreducibleProductFiniteLengthProof

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis KTheory GeneralLinear.Iwasawa JacquetLanglands BaseChange
open NormalizedTwoCocycle.Extension (projection inl projection_surjective)
open scoped Classical NNReal
attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace

private theorem finiteLength_density {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (GeneralLinear 2 F) W) (ha : IsAdmissible ρ)
    (hl : (SmoothRep.of ρ ha.1).HasFiniteLength) :
    ∃ θ, IsCharacterFunction ρ ha θ ∧
      ∀ x, IsRegularSemisimple x → HasCharacterValue ρ ha x (θ x) := by
  let : MeasurableSpace (GeneralLinear 2 F) := borel _
  have : BorelSpace (GeneralLinear 2 F) := ⟨rfl⟩
  let J := SmoothRep.of ρ ha.1
  obtain ⟨r, σ, hσ, hi, -, he⟩ := Character.exists_irreducible_subquotients_distribution_sum J ha hl
  choose Θ hΘ loc using fun i => characterLocalIntegrability F 2 (σ i).representation (hσ i) (hi i)
  let θ := fun x => ∑ i, Θ i x
  have hθ : IsCharacterFunction ρ ha θ := by
    intro μ hμ
    refine ⟨locallyIntegrable_finsetSum _ fun i _ => (hΘ i μ).1, fun f => ?_⟩
    change Character.distribution μ J.representation ha f = _
    rw [he μ, LinearMap.sum_apply]
    have hf (i) : Integrable (fun x => f x * Θ i x) μ :=
      (hΘ i μ).1.integrable_smul_left_of_hasCompactSupport f.continuous f.hasCompactSupport
    rw [Finset.sum_congr rfl fun i _ => (hΘ i μ).2 f, ← integral_finsetSum _ fun i _ => hf i]
    simp only [θ, Finset.mul_sum]
  refine ⟨θ, hθ, fun x hx => hθ.hasCharacterValue ?_⟩
  have hh : ∀ᶠ y in nhds x, ∀ i, Θ i y = Θ i x := Filter.eventually_all.mpr fun i => loc i x hx
  exact hh.mono fun _ hy => Finset.sum_congr rfl fun i _ => hy i

omit [CharZero F] in
private theorem principal_length (χ : Fin 2 → Fˣ →* ℂˣ) (hχ : ∀ i, IsOpen ((χ i).ker : Set Fˣ)) :
    (SmoothRep.of (rankTwoLinearPrincipal χ) (rankTwoLinearPrincipal_admissible χ hχ).1).HasFiniteLength := by
  let T : (AllFieldBZ.LocalFieldPackage.ofField F).TopologicalData := LocalFieldData.ofInstances F
  exact AllFieldBZ.Classification.irreducibleProductFiniteLength (AllFieldBZ.LocalFieldPackage.ofField F)
    T 2 (by decide) (GeneralLinear.BlockShape.singletons 2)
    (fun i => (rankTwoLineObject χ hχ i).obj) (fun i => (rankTwoLineObject χ hχ i).property.1)

/-- A finite-length character nonzero on a match has nonzero star
transform somewhere on the regular power locus. The values may be given
by any representative on the regular power fibres. -/
theorem exists_rankTwo_matched_star_ne_zero {n : ℕ} [NeZero n] (hn : (n : F) ≠ 0)
    (K : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H 0))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (GeneralLinear 2 F) W)
    (ha : IsAdmissible ρ) (hl : (SmoothRep.of ρ ha.1).HasFiniteLength)
    (b : GeneralLinear 2 F → ℂ)
    (hb : ∀ x : GeneralLinear 2 F, IsRegularSemisimple (x ^ n) →
      ∀ t, t ^ n = x ^ n → HasCharacterValue ρ ha t (b t)) :
    let σ := K.pointwiseMul (determinantTwist H 0)
    letI := D.topology
    haveI := D.isTopologicalGroup
    letI : MeasurableSpace (GeneralLinear 2 F) := borel _
    haveI : BorelSpace (GeneralLinear 2 F) := ⟨rfl⟩
    ∀ (μ : Measure (GeneralLinear 2 F)) [μ.IsHaarMeasure]
      (k : SchwartzBruhat σ.Extension) (f : SchwartzBruhat (GeneralLinear 2 F)),
      (∀ a x, k (inl σ a * x) = (ε.val a : ℂ)⁻¹ * k x) →
      KPStarOrbitalMatch hn K H 0 f k → Character.distribution μ ρ ha f ≠ 0 →
      ∃ x, IsRegularSemisimple (x ^ n) ∧ kpStarCharacterTransform hn K H 0 ε b x ≠ 0 := by
  intro σ
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_secondCountableTopology F 2
  have : T2Space σ.Extension := D.t2Space
  have : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  have : TotallyDisconnectedSpace σ.Extension := D.totallyDisconnectedSpace
  let : MeasurableSpace σ.Extension := borel _
  have : BorelSpace σ.Extension := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear 2 F) := borel _
  have : BorelSpace (GeneralLinear 2 F) := ⟨rfl⟩
  intro μ _ k f hk hm hne
  let : Fintype (rootsOfUnity n F) := Fintype.ofFinite _
  have : Finite (projection σ).ker := finite_ker_projection σ hn
  have : SecondCountableTopology σ.Extension := D.secondCountableTopology (projection_surjective σ)
  have : PolishSpace σ.Extension := QuotientIntegration.polishSpace_of_locallyCompact_group _
  let ν : Measure σ.Extension := Measure.haar
  have : ν.IsHaarMeasure := inferInstanceAs Measure.haar.IsHaarMeasure
  let η := ν.map (projection σ)
  have : η.IsHaarMeasure := Measure.isHaarMeasure_map ν (projection σ) D.continuous_projection
    (projection_surjective σ) (isProperMap_iff_tendsto_cocompact.mp (isProperMap_projection σ D hn)).2
  obtain ⟨θ,hθ,val⟩ := finiteLength_density ρ ha hl
  by_contra! hz
  have hf : Integrable (fun x => θ x * f x) η := by
    simpa only [smul_eq_mul] using (hθ η).1.integrable_smul_right_of_hasCompactSupport
      f.continuous f.hasCompactSupport
  let d := (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ)^2
  have he : 0 * (∫ u, k u * (0 : ℂ) ∂ν) = d * ∫ x, θ x * f x ∂η := by
    refine PowerTransfer.integral_transfer hn K H 0 ε kpWeylTorusPowerIntegral
      D.continuous_projection.measurable ν f θ k (fun _ => 0) 0 hf (by simp)
      (hm.averaged (ε := ε) fun a x => by rw [Units.val_inv_eq_inv_val]; exact hk a x) ?_ (by intros; simp) (by intros; rfl) ?_
    · intro t ht u
      exact (val _ (isRegularSemisimple_conj ht u)).unique ((val _ ht).conjugate u)
    · intro x hx
      rw [zero_mul]
      have hx' := hz x hx
      rw [kpStarCharacterTransform, div_eq_zero_iff] at hx'
      have hnz := Complex.ofReal_ne_zero.mpr (kpWeylDiscriminantFactor_pos hx).ne'
      have hc := Complex.ofReal_ne_zero.mpr (kpCharacterLiftConstant_pos F 2 n 0).ne'
      rw [← (mul_eq_zero.mp (hx'.resolve_right hnz)).resolve_left (inv_ne_zero hc)]
      refine finsum_congr fun t => finsum_congr fun ht => ?_
      have hr : IsRegularSemisimple (t ^ n) := ht.symm ▸ hx
      rw [(hb x hx t ht).unique (val _ (rankTwo_regular_of_power hr))]
  have hd : d ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (AbsoluteValue.pos _ hn).ne')
  rw [zero_mul] at he
  have he' : Character.distribution η ρ ha f = 0 := by
    rw [(hθ η).2 f]
    simpa only [mul_comm] using (mul_eq_zero.mp he.symm).resolve_left hd
  have hs : μ = μ.haarScalarFactor η • η := Measure.isMulLeftInvariant_eq_smul μ η
  apply hne
  calc
    _ = (μ.haarScalarFactor η : ℂ) * Character.distribution η ρ ha f := by
      rw [← distribution_smul_measure η ρ ha _ f]
      congr 2
    _ = 0 := by rw [he', mul_zero]

/-- Nonvanishing of a matched trace on a full ordinary principal series
detects triviality on roots of unity in each coordinate. -/
theorem kpRankTwoMatchedPrincipal : KPRankTwoMatchedPrincipalStatement := by
  intro F _ _ _ _ _ n _ hn hζ K H hH hK σ D ε
  let := D.topology
  have := D.isTopologicalGroup
  let : MeasurableSpace (GeneralLinear 2 F) := borel _
  have : BorelSpace (GeneralLinear 2 F) := ⟨rfl⟩
  intro μ _ χ hχ k f hk hm hne
  obtain ⟨b,hb⟩ := rankTwoLinearPrincipal_transform hn hζ K H hH hK ε χ hχ
  obtain ⟨x,hx,hnx⟩ := exists_rankTwo_matched_star_ne_zero hn K H D ε _
    (rankTwoLinearPrincipal_admissible χ hχ) (principal_length χ hχ) b (fun x hx => (hb x hx).1)
    μ k f hk hm hne
  by_contra h
  have hbad : ¬ ((∀ z : rootsOfUnity n F, χ 0 z.val = 1) ∧ (∀ z : rootsOfUnity n F, χ 1 z.val = 1)) :=
    fun hh => h (Fin.forall_fin_two.mpr hh)
  apply hnx
  apply (hb x hx).2.unique _ hx
  exact ⟨fun _ _ _ _ => by rw [ite_eq_right hbad, mul_zero], fun _ => rfl⟩

end Langlands.KazhdanPatterson
