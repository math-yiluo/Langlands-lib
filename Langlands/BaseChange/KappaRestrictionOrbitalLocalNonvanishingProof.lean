import Langlands.BaseChange.KappaRestrictionOrbitalLocalNonvanishingStatement
import Langlands.BaseChange.WeightedRegularOrbitalCharts
import Langlands.BaseChange.OrdinaryRegularProfileRestriction
import Langlands.BaseChange.CyclicInductionRestriction
import Langlands.BaseChange.TraceDistributionHaarScaling
import Langlands.Global.AdelicFunctoriality.LocalNormNeighborhood
import Langlands.Galois.Local.AbsoluteDefinitions

/-!
# Nonvanishing of `κ`-orbital integrals near a regular element of `GL_m(E)`

The module proves `KappaRestrictionOrbitalLocalNonvanishingStatement`. The main step is a
statement on `GL_n(F)` for an arbitrary locally constant character `ω` of `GL_n(F)`: a nonzero
`ω`-weighted orbital integral at a regular semisimple element stays nonzero, for every choice of
compatible measures, on an open neighbourhood of regular semisimple elements on whose
centralizers `ω` is trivial (`exists_isOpen_weightedOrbitalIntegral_ne_zero`). The statement
then follows for `ω = κ ∘ det` by pulling the neighbourhood back along the continuous map
`restrictionEmbedding b m`.
-/

noncomputable section

namespace Langlands.BaseChange

open Set MeasureTheory MeasureTheory.Measure _root_.Topology
open scoped NNReal
open Langlands.HarmonicAnalysis Langlands.JacquetLanglands Langlands.QuotientIntegration
  Langlands.TraceFormula
open Langlands.Topology (HasCompactOpenNeighborhoodBasis hasCompactOpenNeighborhoodBasis_of_mathlib)
open SigmaLiftCharacterIdentity (coefficients coefficients_conj continuous_coefficients)

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v

section Scaling

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- Two compatible choices of a Haar measure on `G`, a right Haar measure on the centralizer
of `δ` and a quotient measure give quotient measures that differ by a nonzero scalar. -/
theorem exists_quotient_eq_smul_of_isCompatible (δ : G)
    {μ μ' : Measure G} [μ.IsHaarMeasure] [μ'.IsHaarMeasure]
    {μ₁ μ₂ : Measure (twistedCentralizer (MonoidHom.id G) δ)}
    [μ₁.IsHaarMeasure] [μ₁.IsMulRightInvariant] [μ₂.IsHaarMeasure] [μ₂.IsMulRightInvariant]
    {ν₁ ν₂ : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))}
    (h₁ : IsCompatible _ μ μ₁ ν₁) (h₂ : IsCompatible _ μ' μ₂ ν₂) :
    ∃ c : ℝ≥0, c ≠ 0 ∧ ν₂ = c • ν₁ := by
  have hclosed := isClosed_twistedCentralizer (MonoidHom.id G) continuous_id δ
  let : LocallyCompactSpace (twistedCentralizer (MonoidHom.id G) δ) :=
    hclosed.locallyCompactSpace
  let : SecondCountableTopology (twistedCentralizer (MonoidHom.id G) δ) :=
    IsEmbedding.subtypeVal.secondCountableTopology
  let a := haarScalarFactor μ' μ
  have ha : 0 < a := haarScalarFactor_pos_of_isHaarMeasure μ' μ
  have hμ : μ' = a • μ := isMulLeftInvariant_eq_smul μ' μ
  have h₁' : IsCompatible _ μ' μ₁ (a • ν₁) := hμ ▸ h₁.smul_ambient ha.ne'
  let b := haarScalarFactor μ₂ μ₁
  have hb : 0 < b := haarScalarFactor_pos_of_isHaarMeasure μ₂ μ₁
  have hμ₂ : μ₂ = b • μ₁ := isMulLeftInvariant_eq_smul μ₂ μ₁
  have heq : a • ν₁ = b • ν₂ := h₁'.eq_smul_of_subgroup_smul hclosed h₂ hμ₂
  refine ⟨b⁻¹ * a, mul_ne_zero (inv_ne_zero hb.ne') ha.ne', ?_⟩
  rw [mul_smul, heq, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]

/-- Two compatible choices of measures give weighted orbital integrals that differ by a
nonzero real scalar. -/
theorem weightedOrbitalIntegral_ne_zero_of_isCompatible (ω : G →* Circle) (δ : G)
    (hω : ∀ t ∈ twistedCentralizer (MonoidHom.id G) δ, ω t = 1)
    {μ μ' : Measure G} [μ.IsHaarMeasure] [μ'.IsHaarMeasure]
    {μ₁ μ₂ : Measure (twistedCentralizer (MonoidHom.id G) δ)}
    [μ₁.IsHaarMeasure] [μ₁.IsMulRightInvariant] [μ₂.IsHaarMeasure] [μ₂.IsMulRightInvariant]
    {ν₁ ν₂ : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))}
    (h₁ : IsCompatible _ μ μ₁ ν₁) (h₂ : IsCompatible _ μ' μ₂ ν₂) (f : G → ℂ) :
    weightedOrbitalIntegral ω δ hω ν₂ f ≠ 0 ↔ weightedOrbitalIntegral ω δ hω ν₁ f ≠ 0 := by
  obtain ⟨c, hc, rfl⟩ := exists_quotient_eq_smul_of_isCompatible δ h₁ h₂
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have h : weightedOrbitalIntegral ω δ hω (c • ν₁) f =
      (c : ℝ) • weightedOrbitalIntegral ω δ hω ν₁ f :=
    integral_smul_nnreal_measure _ _
  rw [h]
  exact ⟨fun hne hz => hne (by rw [hz, smul_zero]), smul_ne_zero hc'⟩

end Scaling

section Chart

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {B : Type v} [TopologicalSpace B] {R : Set G} {p : R → B}

omit [IsTopologicalGroup G] in
/-- A character trivial on the fixed centralizer of an ordinary orbital chart is trivial on the
centralizer of every point of the chart. -/
theorem RegularOrbitalChart.weight_trivial_of_mem_parameters
    (c : RegularOrbitalChart (MonoidHom.id G) p) (ω : G →* Circle)
    (hω : ∀ t ∈ c.centralizer, ω t = 1) (r : R) (hr : p r ∈ c.parameters) :
    ∀ t ∈ twistedCentralizer (MonoidHom.id G) r.val, ω t = 1 := by
  obtain ⟨x, hx⟩ := c.exists_chart_mk r hr
  let s : G := c.representative ⟨p r, hr⟩
  have hr' : r.val = x⁻¹ * s * x := by
    have h := c.apply_mk ⟨p r, hr⟩ x
    rw [hx] at h
    exact h
  intro t ht
  have ht' : t⁻¹ * (x⁻¹ * s * x) * t = x⁻¹ * s * x := by
    have h : t⁻¹ * r.val * t = r.val := ht
    rwa [hr'] at h
  have hmem : x * t * x⁻¹ ∈ twistedCentralizer (MonoidHom.id G) s := by
    change (x * t * x⁻¹)⁻¹ * s * (x * t * x⁻¹) = s
    calc (x * t * x⁻¹)⁻¹ * s * (x * t * x⁻¹) = x * (t⁻¹ * (x⁻¹ * s * x) * t) * x⁻¹ := by
          group
      _ = x * (x⁻¹ * s * x) * x⁻¹ := by rw [ht']
      _ = s := by group
  rw [c.stabilizer] at hmem
  calc ω t = ω (x * t * x⁻¹) := by
        rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
    _ = 1 := hω _ hmem

end Chart

section GeneralLinear

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {n : ℕ}
  [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]

/-- Let `ω` be a locally constant character of `GL_n(F)` and `φ` a Schwartz–Bruhat function. If
the `ω`-weighted orbital integral of `φ` at a regular semisimple `γ₀` is nonzero for one
compatible choice of measures, then on an open neighbourhood of `γ₀` every element is regular
semisimple, `ω` is trivial on its centralizer, and its `ω`-weighted orbital integral of `φ` is
nonzero for every compatible choice of measures. -/
theorem exists_isOpen_weightedOrbitalIntegral_ne_zero
    (ω : GeneralLinear n F →* Circle) (hω : IsLocallyConstant fun x => (ω x : ℂ))
    (φ : SchwartzBruhat (GeneralLinear n F)) {γ₀ : GeneralLinear n F}
    (hγ₀ : IsRegularSemisimple γ₀) (hω₀ : ∀ t ∈ glCentralizer γ₀, ω t = 1)
    (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure]
    (μ₀ : Measure (glCentralizer γ₀)) [μ₀.IsHaarMeasure] [μ₀.IsMulRightInvariant]
    (ν₀ : Measure (LeftQuotient (glCentralizer γ₀)))
    (hν₀ : IsCompatible (glCentralizer γ₀) μ μ₀ ν₀)
    (hne : weightedOrbitalIntegral ω γ₀ hω₀ ν₀ φ ≠ 0) :
    ∃ V : Set (GeneralLinear n F), IsOpen V ∧ γ₀ ∈ V ∧ ∀ γ ∈ V, IsRegularSemisimple γ ∧
      ∃ hωγ : ∀ t ∈ glCentralizer γ, ω t = 1,
        ∀ (μ' : Measure (GeneralLinear n F)) [μ'.IsHaarMeasure]
          (μγ : Measure (glCentralizer γ)) [μγ.IsHaarMeasure] [μγ.IsMulRightInvariant]
          (νγ : Measure (LeftQuotient (glCentralizer γ))),
          IsCompatible (glCentralizer γ) μ' μγ νγ →
            weightedOrbitalIntegral ω γ hωγ νγ φ ≠ 0 := by
  let : T2Space F := LocalFieldTopology.t2Space F
  let : TotallyDisconnectedSpace F := LocalFieldTopology.totallyDisconnectedSpace F
  let : T2Space (GeneralLinear n F) := LocalFieldTopology.generalLinear_t2Space F n
  let : LocallyCompactSpace (GeneralLinear n F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F n
  let : SecondCountableTopology (GeneralLinear n F) :=
    LocalFieldTopology.generalLinear_secondCountableTopology F n
  have hB : HasCompactOpenNeighborhoodBasis (Fin n → F) := hasCompactOpenNeighborhoodBasis_of_mathlib
  let R : Set (GeneralLinear n F) := {r | IsRegularSemisimple r}
  obtain ⟨M, hM, D⟩ := exists_normalizedOrdinaryProfiles F n μ
  let r₀ : R := ⟨γ₀, hγ₀⟩
  obtain ⟨c, hc⟩ := exists_ordinaryRegularOrbitalChart r₀
  have hωc : ∀ t ∈ c.centralizer, ω t = 1 := c.weight_trivial_of_chartPoint ω r₀ hc hω₀
  obtain ⟨K, hK₀, hKo, hKc, hKV⟩ := hB (coefficients γ₀) c.parameters (c.isOpen.mem_nhds hc)
  -- The clopen set of elements whose characteristic coefficients lie in `K`.
  let W : Set (GeneralLinear n F) := coefficients ⁻¹' K
  have hWo : IsOpen W := hKo.preimage continuous_coefficients
  have hWc : IsClosed W := hKc.isClosed.preimage continuous_coefficients
  have hWR : W ⊆ R := by
    intro g hg
    let t : c.parameters := ⟨coefficients g, hKV hg⟩
    have h : coefficients (c.representative t).val = coefficients g :=
      c.representative_parameter t
    change IsRegularSemisimple g
    rw [isRegularSemisimple_iff_separable_coefficients, ← h]
    exact (isRegularSemisimple_iff_separable_coefficients _).mp (c.representative t).property
  -- Cut `φ` off to `W`; the cutoff is supported in the regular locus.
  let ψ : SchwartzBruhat (GeneralLinear n F) :=
    SchwartzBruhat.extendZero hWo (SchwartzBruhat.restrictClosed hWc φ)
  have hψW (g : GeneralLinear n F) (hg : g ∈ W) : ψ g = φ g := by
    simp only [ψ, SchwartzBruhat.extendZero_apply_of_mem hWo _ hg,
      SchwartzBruhat.restrictClosed_apply]
  have hψR : Function.support ψ ⊆ R :=
    (SchwartzBruhat.support_extendZero_subset hWo _).trans hWR
  have hcut (r : R) (hr : coefficients r.val ∈ K) :
      normalizedWeightedIntegral M ω (φ : GeneralLinear n F → ℂ) r =
        normalizedWeightedIntegral M ω (ψ : GeneralLinear n F → ℂ) r := by
    refine normalizedWeightedIntegral_congr_orbit ω r fun x => (hψW _ ?_).symm
    change coefficients (x⁻¹ * r.val * x) ∈ K
    rwa [coefficients_conj]
  -- The points of the locus with coefficients in `K`.
  let Y : Set R := {r | coefficients r.val ∈ K}
  have hYo : IsOpen Y := hKo.preimage D.continuous
  have hωY (y : Y) : ∀ t ∈ twistedCentralizer (MonoidHom.id _) (y.val : GeneralLinear n F),
      ω t = 1 :=
    c.weight_trivial_of_mem_parameters ω hωc y.val (hKV y.property)
  have hloc := locallyConstant_normalizedWeightedIntegral_pullback D hM hB
    exists_ordinaryRegularOrbitalChart ω hω ψ hψR (Subtype.val : Y → R) continuous_subtype_val
    (fun y t ht => hωY y t ht)
  let y₀ : Y := ⟨r₀, hK₀⟩
  obtain ⟨O, hOo, hy₀O, hO⟩ := hloc.exists_open y₀
  -- The value at `γ₀` for the normalized measures is nonzero.
  have hM₀ : normalizedWeightedIntegral M ω (φ : GeneralLinear n F → ℂ) r₀ ≠ 0 := by
    let : (M.centralizer r₀).IsHaarMeasure := M.haar r₀
    let : (M.centralizer r₀).IsMulRightInvariant := M.rightInvariant r₀
    rw [normalizedWeightedIntegral_of_trivial ω _ r₀ hω₀]
    exact (weightedOrbitalIntegral_ne_zero_of_isCompatible ω γ₀ hω₀ hν₀ (M.compatible r₀)
      φ).mpr hne
  refine ⟨Subtype.val '' (Subtype.val '' O : Set R),
    D.isOpen.isOpenMap_subtype_val _ (hYo.isOpenMap_subtype_val _ hOo),
    ⟨r₀, ⟨y₀, hy₀O, rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨_, ⟨y, hyO, rfl⟩, rfl⟩
  refine ⟨y.val.property, hωY y, fun μ' _ μγ _ _ νγ hνγ => ?_⟩
  let r : R := y.val
  let : (M.centralizer r).IsHaarMeasure := M.haar r
  let : (M.centralizer r).IsMulRightInvariant := M.rightInvariant r
  refine (weightedOrbitalIntegral_ne_zero_of_isCompatible ω r.val (hωY y) (M.compatible r) hνγ
    φ).mpr ?_
  have hval : normalizedWeightedIntegral M ω (φ : GeneralLinear n F → ℂ) r =
      normalizedWeightedIntegral M ω (φ : GeneralLinear n F → ℂ) r₀ := by
    rw [hcut r y.property, hcut r₀ hK₀]
    exact hO y hyO
  rw [← normalizedWeightedIntegral_of_trivial ω _ r (hωY y), hval]
  exact hM₀

end GeneralLinear

section NormSubgroup

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {E : Type v} [Field E] [Algebra F E] [FiniteDimensional F E]

/-- Over a nonarchimedean local field of characteristic zero, the norm subgroup of a finite
extension is open in the units of the base. -/
theorem isOpen_normSubgroup_of_localField :
    IsOpen (LocalClassField.normSubgroup F E : Set Fˣ) := by
  apply Subgroup.isOpen_of_mem_nhds
  have hd : Module.finrank F E ≠ 0 := Module.finrank_pos.ne'
  have hpow : Set.range (fun x : Fˣ => x ^ Module.finrank F E) ∈ 𝓝 (1 : Fˣ) := by
    let := LocalGalois.localNormedField F
    have := LocalGalois.localNormedField_complete F
    exact Global.AdelicFunctoriality.range_pow_mem_nhds_one hd
  refine Filter.mem_of_superset hpow ?_
  rintro _ ⟨u, rfl⟩
  refine ⟨Units.map (algebraMap F E).toMonoidHom u, Units.ext ?_⟩
  exact Algebra.norm_algebraMap (u : F)

/-- A character of `F^×` whose kernel is the norm subgroup is locally constant. -/
theorem isLocallyConstant_of_ker_eq_normSubgroup (κ : Fˣ →* Circle)
    (hκ : κ.ker = LocalClassField.normSubgroup F E) :
    IsLocallyConstant fun x => (κ x : ℂ) := by
  have hker : IsOpen (κ.ker : Set Fˣ) := by
    rw [hκ]
    exact isOpen_normSubgroup_of_localField
  refine (IsLocallyConstant.iff_exists_open _).2 fun x => ⟨(fun y => x⁻¹ * y) ⁻¹' κ.ker,
    hker.preimage (continuous_const.mul continuous_id), by simp, fun y hy => ?_⟩
  have h : κ (x⁻¹ * y) = 1 := hy
  rw [map_mul, map_inv, inv_mul_eq_one] at h
  rw [h]

end NormSubgroup

/-- A nonzero `κ`-orbital integral at a regular semisimple element `restrictionEmbedding b m h₀`
stays nonzero, for every compatible choice of measures, at `restrictionEmbedding b m h` for all
`h` in an open neighbourhood of `h₀` in `GL_m(E)`. -/
theorem kappaRestrictionOrbitalLocalNonvanishing :
    KappaRestrictionOrbitalLocalNonvanishingStatement.{u, v} := by
  intro F _ _ _ _ _ E _ _ _ _ _ _ _ d m b κ _ hκ
  let : MeasurableSpace (GeneralLinear (m * d) F) := borel _
  have : BorelSpace (GeneralLinear (m * d) F) := ⟨rfl⟩
  intro φ h₀ hreg₀ μ _ μ₀ _ _ ν₀ hν₀ hne
  let : T2Space F := LocalFieldTopology.t2Space F
  let : T2Space E := LocalFieldTopology.t2Space E
  let ω : GeneralLinear (m * d) F →* Circle := κ.comp GeneralLinear.determinant
  have hω₀ : ∀ t ∈ glCentralizer (restrictionEmbedding b m h₀), ω t = 1 := by
    by_contra h
    exact hne (by rw [kappaOrbitalIntegral, dite_eq_right h])
  have hne' : weightedOrbitalIntegral ω (restrictionEmbedding b m h₀) hω₀ ν₀ φ ≠ 0 := by
    rwa [kappaOrbitalIntegral, dite_eq_left hω₀] at hne
  have hω : IsLocallyConstant fun x => (ω x : ℂ) :=
    (isLocallyConstant_of_ker_eq_normSubgroup (E := E) κ hκ).comp_continuous
      Matrix.GeneralLinearGroup.continuous_det
  obtain ⟨V, hVo, hV₀, hV⟩ :=
    exists_isOpen_weightedOrbitalIntegral_ne_zero ω hω φ hreg₀ hω₀ μ μ₀ ν₀ hν₀ hne'
  refine ⟨restrictionEmbedding b m ⁻¹' V,
    hVo.preimage (isClosedEmbedding_restrictionEmbedding b).continuous, hV₀, fun h hh => ?_⟩
  obtain ⟨hreg, hωh, hneh⟩ := hV _ hh
  refine ⟨hreg, fun μ' _ μh _ _ νh hνh => ?_⟩
  rw [kappaOrbitalIntegral, dite_eq_left hωh]
  exact hneh μ' μh νh hνh

end Langlands.BaseChange
