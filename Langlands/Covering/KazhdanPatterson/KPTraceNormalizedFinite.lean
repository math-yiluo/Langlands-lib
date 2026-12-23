import Langlands.Covering.KazhdanPatterson.KPTraceRealizedScales
import Langlands.Covering.KazhdanPatterson.KPTraceNormalizedMatch

/-! # Prescribed central measures and test multipliers at selected finite places -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory GeneralLinear HarmonicAnalysis HarmonicAnalysis.Distribution
open NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity Automorphic
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open scoped NNReal ENNReal Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open Global KTheory BaseChange JacquetLanglands
open TraceFormula AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open private KPTraceCoverData.open_units_ker from
  Langlands.Covering.KazhdanPatterson.KPFixedCentrePowerFactors
open private KPTraceCoverData.selectedAt_of_match from
  Langlands.Covering.KazhdanPatterson.KPTraceSelectedRemoval

/-- Projection of a central extension restricted to its centre. -/
def kpTraceCentreProjection {G A : Type} [Group G] [CommGroup A] (σ : CentralTwoCocycle G A) :
    Subgroup.center σ.Extension →* Subgroup.center G :=
  ((projection σ).comp (Subgroup.center σ.Extension).subtype).codRestrict
    (Subgroup.center G) fun z => σ.right_mem_center z.property

/-- The two local central measures agree after projection and powering. -/
def kpTraceProjectedCentre {G A : Type} [Group G] [CommGroup A] (σ : CentralTwoCocycle G A)
    (q : ℕ) [MeasurableSpace (Subgroup.center G)] [MeasurableSpace (Subgroup.center σ.Extension)]
    (m : Measure (Subgroup.center G)) (p : Measure (Subgroup.center σ.Extension)) : Prop :=
  p.map (kpTraceCentreProjection σ) = m.map (fun z => z ^ q)

private theorem map_rescaled {X Y U V : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace V] (π : Y → X) (k : Y → V) (e : X → U)
    (pr : V → U) (f : U → U) (g : X → X) (hπ : Measurable π) (hk : Measurable k)
    (he : Measurable e) (hpr : Measurable pr) (hf : Measurable f) (hg : Measurable g)
    (hcomm : pr ∘ k = e ∘ π) (hpow : f ∘ e = e ∘ g)
    (μ : Measure X) (ν : Measure Y) (p : Measure V) (b : ℝ≥0) (hb : b ≠ 0)
    (hp : b • p = ν.map k) (hν : ν.map π = b • μ.map g) : p.map pr = (μ.map e).map f := by
  rw [show p = b⁻¹ • ν.map k by rw [← hp,inv_smul_smul₀ hb], Measure.map_smul _ hpr.aemeasurable,
    Measure.map_map hpr hk,hcomm,← Measure.map_map he hπ,hν,Measure.map_smul _ he.aemeasurable,
    inv_smul_smul₀ hb,Measure.map_map he hg,Measure.map_map hf he,hpow]

private theorem exists_scaledCentre {X Y : Type} [Group X] [Group Y]
    [TopologicalSpace X] [IsTopologicalGroup X] [TopologicalSpace Y] [IsTopologicalGroup Y]
    [MeasurableSpace (Subgroup.center X)] [BorelSpace (Subgroup.center X)]
    [MeasurableSpace (Subgroup.center Y)] [BorelSpace (Subgroup.center Y)]
    (e : X ≃* Y) (he : IsHomeomorph e)
    (μ : Measure (Subgroup.center Y)) [μ.IsHaarMeasure] (b : ℝ≥0) (hb : 0 < b) :
    ∃ p : Measure (Subgroup.center X), p.IsHaarMeasure ∧ b • p = μ.map (Subgroup.centerCongr e.symm) := by
  have hi : Continuous e.symm := ((Equiv.isHomeomorph_iff e.toEquiv).mp he).2
  let k : Subgroup.center Y ≃ₜ* Subgroup.center X :=
    { Subgroup.centerCongr e.symm with
      continuous_toFun := (hi.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (he.continuous.comp continuous_subtype_val).subtype_mk _ }
  have := k.isHaarMeasure_map μ
  exact ⟨b⁻¹ • μ.map k,Measure.IsHaarMeasure.nnreal_smul _ (inv_ne_zero hb.ne'),smul_inv_smul₀ hb.ne' _⟩

private theorem projected_average {X Y A : Type} [Group X] [Group Y] [CommGroup A] [Fintype A]
    [TopologicalSpace X] [IsTopologicalGroup X] [TopologicalSpace Y] [IsTopologicalGroup Y] [T2Space Y]
    [MeasurableSpace (Subgroup.center X)] [BorelSpace (Subgroup.center X)]
    [MeasurableSpace (Subgroup.center Y)] [BorelSpace (Subgroup.center Y)]
    (e : X ≃* Y) (he : IsHomeomorph e)
    (m : Measure (Subgroup.center X)) (μ : Measure (Subgroup.center Y)) [μ.IsHaarMeasure]
    (b : ℝ≥0) (hb : b • m = μ.map (Subgroup.centerCongr e.symm))
    (ι : A →* Y) (hι : ∀ a, ι a ∈ Subgroup.center Y) (ε : A →* ℂˣ)
    (ω : Subgroup.center X →* ℂˣ) (χ : Subgroup.center Y →* ℂˣ)
    (hω : Continuous ω) (hχ : ω.comp (Subgroup.centerCongr e.symm).toMonoidHom = χ)
    (hε : ∀ a, χ ⟨ι a,hι a⟩ = ε a) (u : SchwartzBruhat Y) :
    centerAverage m ω ((b : ℂ) • ((kpTraceProjectedFactor ι ε u : Y → ℂ) ∘ e)) =
      centerAverage μ χ u ∘ e := by
  have hi : Continuous e.symm := ((Equiv.isHomeomorph_iff e.toEquiv).mp he).2
  let k : Subgroup.center Y ≃ₜ* Subgroup.center X :=
    { Subgroup.centerCongr e.symm with
      continuous_toFun := (hi.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (he.continuous.comp continuous_subtype_val).subtype_mk _ }
  have ho : Continuous χ := hχ ▸ hω.comp k.continuous
  rw [kpTrace_centerAverage_rescale,hb,← kpTraceProjectedFactor_centerAverage ι ε μ χ ho hι hε u,← hχ]
  let f := kpTraceProjectedFactor ι ε u
  funext g
  refine (integral_map_equiv k.toHomeomorph.toMeasurableEquiv
    (fun z => f (e (z.val * g)) * (ω z : ℂ))).trans ?_
  apply integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  change f (e (e.symm z.val * g)) * (ω (k z) : ℂ) = f (z.val * e g) * (ω (k z) : ℂ)
  rw [map_mul, MulEquiv.apply_symm_apply]

namespace KPTracePlace
variable {r n : ℕ} [NeZero n] {c : ℤ} (p : KPTracePlace r n c)

def finiteMultiplier : ℝ≥0 :=
  let d := kpCenterDegree (r+1) n c
  n * Real.toNNReal ((d : ℝ) / LocalField.residueNormalizedAbsoluteValue p.F (d : p.F))

theorem finiteMultiplier_pos : 0 < p.finiteMultiplier := by
  let d := kpCenterDegree (r+1) n c
  have hd : 0 < d := Int.gcd_pos_of_ne_zero_left _ (by exact_mod_cast NeZero.ne n)
  exact mul_pos (by exact_mod_cast NeZero.pos n) (Real.toNNReal_pos.mpr
    (div_pos (by exact_mod_cast hd) ((LocalField.residueNormalizedAbsoluteValue p.F).pos
      (show (d : p.F) ≠ 0 by exact_mod_cast hd.ne'))))

theorem finiteMultiplier_complex :
    let d := kpCenterDegree (r+1) n c
    (p.finiteMultiplier : ℂ) = n * ((d : ℂ) /
      (LocalField.residueNormalizedAbsoluteValue p.F (d : p.F) : ℂ)) := by
  intro d
  have hp := p.finiteMultiplier_pos
  unfold finiteMultiplier at hp ⊢
  have he := Real.toNNReal_pos.mp (pos_of_mul_pos_right hp zero_le)
  rw [NNReal.coe_mul,Real.coe_toNNReal _ he.le, NNReal.coe_natCast, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_div, Complex.ofReal_natCast]

private theorem projected_scaled_centre {U : Type} [CommGroup U] (τ : CentralTwoCocycle p.Lin U)
    [TopologicalSpace τ.Extension] [MeasurableSpace (Subgroup.center p.Lin)]
    [BorelSpace (Subgroup.center p.Lin)] [MeasurableSpace (Subgroup.center τ.Extension)]
    [BorelSpace (Subgroup.center τ.Extension)] (j : τ.Extension ≃* p.E) (hj : IsHomeomorph j)
    (hr : ∀ y, projection p.G (j y) = projection τ y) (ht : Continuous (projection τ))
    (ν : Measure (Subgroup.center p.E)) [ν.IsHaarMeasure] (hc : p.CoefficientMeasure p.μZ ν)
    (u : Measure (Subgroup.center τ.Extension)) (hp : p.finiteMultiplier • u = ν.map (Subgroup.centerCongr j.symm)) :
    kpTraceProjectedCentre τ (n / kpCenterDegree (r+1) n c)
      (p.μZ.map (scalarCenterContinuousEquiv (Nat.succ_pos r))) u := by
  let q := n / kpCenterDegree (r+1) n c
  let e := scalarCenterContinuousEquiv (R := p.F) (Nat.succ_pos r)
  let π := kpCenterScalarProjection p.G (Nat.succ_pos r)
  let k := Subgroup.centerCongr j.symm
  let pr := kpTraceCentreProjection τ
  have hπ : Continuous π := continuous_kpCenterScalarProjection p.G p.D (Nat.succ_pos r)
  have hi : Continuous j.symm := ((Equiv.isHomeomorph_iff j.toEquiv).mp hj).2
  have hk : Continuous k := (hi.comp continuous_subtype_val).subtype_mk _
  have hpr : Continuous pr := (ht.comp continuous_subtype_val).subtype_mk _
  have he : pr ∘ k = e ∘ π := by
    funext z
    apply Subtype.ext
    change projection τ (j.symm z.val) = scalar (π z)
    rw [← hr, MulEquiv.apply_symm_apply, scalar_kpCenterScalarProjection]
  have hν' : ν.map π = p.finiteMultiplier • (p.μZ.map (fun z => z ^ q)) := by
    rw [p.project_coefficientMeasure p.μZ ν hc,← Measure.coe_nnreal_smul,finiteMultiplier,
      ENNReal.coe_mul, ENNReal.coe_natCast]
    rfl
  exact map_rescaled π k e pr (fun z => z ^ q) (fun z => z ^ q) hπ.measurable hk.measurable
    e.continuous.measurable hpr.measurable (continuous_pow q).measurable
    (continuous_pow q).measurable he (funext fun z => (map_pow e z q).symm)
    p.μZ ν u _ p.finiteMultiplier_pos.ne' hp hν'
end KPTracePlace

namespace KPTraceCoverData
open scoped KPTracePlace
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  {v : HeightOneSpectrum (𝓞 K)} (d : C.Component v)
set_option quotPrecheck false
local notation "F" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "G" => GeneralLinear (r+1) F
local notation "D" => C.datum
local notation "B" => ((D).localCocycle (.inl v)).Extension
local notation "T" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "j" => WeilHilbertSymbol.kpTraceTwistedEquiv hζ c C.hc C.ρ C.hJ C.s C.hs v
local notation "Z" => Subgroup.center (D).cocycle.Extension
local notation "Ωᵥ" => kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs v
local notation "A" => C.tracePlace d
local notation "σ" => (D).localCocycle (.inl v)
local notation "E₀" => scalarCenterContinuousEquiv (R := F) (Nat.succ_pos r)
local notation "k₀" => Subgroup.centerCongr (j).symm
local notation "q" => n / kpCenterDegree (r+1) n c

/-- A choice of central measures in the restricted product coordinates. -/
def FiniteMeasures [MeasurableSpace (Subgroup.center G)] [MeasurableSpace (Subgroup.center B)]
    (m : Measure (Subgroup.center G)) (p : Measure (Subgroup.center B)) : Prop :=
  m = Measure.map (α := (A).Fˣ) (β := Subgroup.center G) (E₀) (A).μZ ∧
    ∃ ν : Measure (Subgroup.center (A).E), ν.IsHaarMeasure ∧
    (A).CoefficientMeasure (A).μZ ν ∧
      (A).finiteMultiplier • p = Measure.map (α := Subgroup.center (A).E) (β := Subgroup.center B) (k₀) ν

theorem exists_finiteMeasures [MeasurableSpace (Subgroup.center G)] [BorelSpace (Subgroup.center G)]
    [MeasurableSpace (Subgroup.center B)] :
    letI := C.topology
    ∀ [BorelSpace (Subgroup.center B)], ∃ (m : Measure (Subgroup.center G)) (p : Measure (Subgroup.center B)),
      m.IsHaarMeasure ∧ p.IsHaarMeasure ∧ C.FiniteMeasures d m p := by
  let := C.topology
  let := C.group
  intro _
  obtain ⟨ν,hν,hc⟩ := (A).exists_coefficientMeasure (A).μZ
  let j₁ : B ≃* (A).E := j
  have hj : IsHomeomorph j₁ := C.isHomeomorph_twisted v d.D
  obtain ⟨p,hp,he⟩ := exists_scaledCentre j₁ hj ν (A).finiteMultiplier (A).finiteMultiplier_pos
  let : MeasurableSpace Fˣ := borel _
  have : BorelSpace Fˣ := ⟨rfl⟩
  let μ : Measure Fˣ := (A).μZ
  have : μ.IsHaarMeasure := inferInstanceAs (A).μZ.IsHaarMeasure
  exact ⟨μ.map (E₀),p,(E₀).isHaarMeasure_map μ,hp,rfl,ν,hν,hc,he⟩

private theorem finite_projected [ms : MeasurableSpace (Subgroup.center G)] [BorelSpace (Subgroup.center G)]
    [ps : MeasurableSpace (Subgroup.center B)] {m : Measure (Subgroup.center G)} {p : Measure (Subgroup.center B)}
    (h : C.FiniteMeasures d m p) :
    letI := C.topology
    ∀ [BorelSpace (Subgroup.center B)], @kpTraceProjectedCentre G (rootsOfUnity n K) _ _ σ (q) ms ps m p := by
  let := C.topology
  intro _
  obtain ⟨rfl,ν,hν,hc,hp⟩ := h
  let τ : CentralTwoCocycle (A).Lin (rootsOfUnity n K) := σ
  let j₁ : τ.Extension ≃* (A).E := j
  let : TopologicalSpace τ.Extension := C.topology (.inl v)
  let : MeasurableSpace (Subgroup.center τ.Extension) := ps
  have : BorelSpace (Subgroup.center τ.Extension) := inferInstanceAs (BorelSpace (Subgroup.center B))
  let : MeasurableSpace (Subgroup.center (A).Lin) := ms
  have : BorelSpace (Subgroup.center (A).Lin) := inferInstanceAs (BorelSpace (Subgroup.center G))
  exact KPTracePlace.projected_scaled_centre (A) τ j₁ (C.isHomeomorph_twisted v d.D)
    (fun y => WeilHilbertSymbol.kpTraceTwistedEquiv_right hζ c C.hc C.ρ C.hJ C.s C.hs v y)
    (C.proj (.inl v)).continuous ν hc p hp

local notation "Compat" => IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val

private theorem finite_scales [MeasurableSpace (Subgroup.center G)] [BorelSpace (Subgroup.center G)]
    [MeasurableSpace (Subgroup.center B)] {m : Measure (Subgroup.center G)} {p : Measure (Subgroup.center B)}
    {ν : Measure (Subgroup.center (A).E)} [ν.IsHaarMeasure]
    (hm : m = Measure.map (α := (A).Fˣ) (β := Subgroup.center G) (E₀) (A).μZ)
    (hp : (A).finiteMultiplier • p = Measure.map (α := Subgroup.center (A).E) (β := Subgroup.center B) (k₀) ν) :
    letI := C.topology
    ∀ [BorelSpace (Subgroup.center B)], C.FactorScales d m p ν 1 (A).finiteMultiplier := by
  let := C.topology
  let := C.group
  intro _ χ Ω h ω ξ η hω hξ hη P x hs hmatch
  let j₁ : B ≃* (A).E := j
  have hj : IsHomeomorph j₁ := C.isHomeomorph_twisted v d.D
  have hcη := C.continuous_restrictedCentre v Ω η hη h.2.1
  have hε := h.finite_coefficient hζ c C.hc C.ρ C.hJ C.s C.hs v C.ε.property
  apply KPTraceCoverData.selectedAt_of_match C d m p ξ η 1 (A).finiteMultiplier P x hs
  have hu : centerAverage p η (C.selectedCover d (A).finiteMultiplier x) =
      centerAverage ν (Ωᵥ Ω) x.2 ∘ j := by
    exact projected_average (X := B) (Y := (A).E) («A» := rootsOfUnity n (A).F)
      j₁ hj p ν _ hp (inl (A).G) (A).G.inl_mem_center (A).ε.val
      η _ hcη hη hε x.2
  let : MeasurableSpace Fˣ := borel _
  have : BorelSpace Fˣ := ⟨rfl⟩
  have hl : centerAverage m ξ (C.selectedLinear d 1 x) = glCentralAverage (A).μZ ω x.1 := by
    have he : ξ = ω.comp (E₀).symm.toMonoidHom := by
      apply MonoidHom.ext
      intro z
      exact (congrArg ξ ((E₀).apply_symm_apply z)).symm.trans (hξ _)
    rw [hm,he]
    have hlin : C.selectedLinear d 1 x = (x.1 : G → ℂ) := by simp [selectedLinear]; rfl
    rw [hlin]
    let μ : Measure Fˣ := (A).μZ
    exact centerAverage_scalar («F» := F) (Nat.succ_pos r) μ ω x.1
  rw [hl,hu]
  let : TopologicalSpace (T).Extension := d.D.topology
  let : MeasurableSpace (Subgroup.center (T).Extension) := borel _
  exact kpTraceFiniteMatch.of_centralAverage C v hmatch hε
    (fun z hz => (h.finite_power hζ c C.hc C.ρ C.hJ C.s C.hs v z hz).trans (hω z).symm)

/-- With these measures the linear multiplier is one and the covering multiplier
is the same for all matching pairs, including the supercuspidal alternatives. -/
def NormalizedFiniteStatement : Prop :=
  ∀ [ms : MeasurableSpace (Subgroup.center G)] [BorelSpace (Subgroup.center G)]
    [ps : MeasurableSpace (Subgroup.center B)] {m : Measure (Subgroup.center G)} {p : Measure (Subgroup.center B)},
    C.FiniteMeasures d m p →
    letI := C.topology
    letI := C.group
    ∀ [BorelSpace (Subgroup.center B)], @kpTraceProjectedCentre G (rootsOfUnity n K) _ _ σ (q) ms ps m p ∧
      ∀ (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ), Compat χ Ω →
      ∀ (ξ : Subgroup.center G →* ℂˣ) (η : Subgroup.center B →* ℂˣ),
        (∀ z, ξ (E₀ z) = centralIdeleCharacter K χ (kpPlaceIdeleInclusion (.inl v) z)) →
        η.comp (k₀).toMonoidHom = Ωᵥ Ω →
        ∀ (P : Prop) (x : (A).Test), (P → (A).IntegralPair x) → (¬P → (A).Matches x) →
          C.ScaledPair d m p ξ η 1 (A).finiteMultiplier P x

theorem normalizedFinite : C.NormalizedFiniteStatement d := by
  let := C.topology
  let := C.group
  intro _ _ _ m p h _
  refine ⟨C.finite_projected d h,?_⟩
  intro χ Ω hχ ξ η hξ hη P x hi hx
  obtain ⟨hm,ν,hν,hc,hp⟩ := h
  let ω : Fˣ →* ℂˣ := (centralIdeleCharacter K χ).toMonoidHom.comp (kpPlaceIdeleInclusion (.inl v))
  have ho := KPTraceCoverData.open_units_ker v ω
    ((centralIdeleCharacter K χ).continuous.comp (continuous_placeInclusion (.inl v)))
  have ht := C.finite_scales d (ν := ν) (m := m) (p := p) hm hp χ Ω hχ ω ξ η (fun _ => rfl) hξ hη
  have hmatch := KPTracePlace.normalizedMatch (A) ν hc x
    (if h : P then Or.inr (hi h) else Or.inl (hx h)) ω ho
  exact ⟨one_pos,(A).finiteMultiplier_pos,ht P x (fun h => ⟨(hi h).1,(hi h).2.1⟩) hmatch,
    fun _ hU => ht False (hU.cut x) False.elim (hU.matching x _ _ ω hmatch)⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
