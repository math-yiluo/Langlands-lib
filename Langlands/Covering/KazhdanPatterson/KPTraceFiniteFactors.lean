import Langlands.Covering.KazhdanPatterson.KPTraceFiniteProjection
import Langlands.Covering.KazhdanPatterson.KPTraceCutReplacement
import Langlands.Covering.KazhdanPatterson.KPTraceFiniteStar

/-! # Finite tensor factors obtained from local comparison pairs -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory GeneralLinear HarmonicAnalysis HarmonicAnalysis.Distribution
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open JacquetLanglands (IsRegularElliptic)
open scoped NNReal Classical
open private map_inl from Langlands.Covering.KazhdanPatterson.KPTraceFiniteStar
private theorem projected_rescaling {X Y A : Type} [Group X] [Group Y] [CommGroup A] [Fintype A]
    [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [TopologicalSpace Y] [IsTopologicalGroup Y] [T2Space Y]
    [MeasurableSpace (Subgroup.center X)] [BorelSpace (Subgroup.center X)]
    [MeasurableSpace (Subgroup.center Y)] [BorelSpace (Subgroup.center Y)]
    (e : X ≃* Y) (he : IsHomeomorph e)
    (m : Measure (Subgroup.center X)) (μ : Measure (Subgroup.center Y))
    [m.IsHaarMeasure] [μ.IsHaarMeasure] (ι : A →* Y) (hι : ∀ a, ι a ∈ Subgroup.center Y) (ε : A →* ℂˣ) :
    ∃ b : ℝ≥0, 0 < b ∧ ∀ (ω : Subgroup.center X →* ℂˣ) (χ : Subgroup.center Y →* ℂˣ),
      Continuous ω → ω.comp (Subgroup.centerCongr e.symm).toMonoidHom = χ →
      (∀ a, χ ⟨ι a,hι a⟩ = ε a) → ∀ u : SchwartzBruhat Y,
      centerAverage m ω ((b : ℂ) • ((kpTraceProjectedFactor ι ε u : Y → ℂ) ∘ e)) =
        centerAverage μ χ u ∘ e := by
  obtain ⟨b,hb,hc⟩ := exists_kpTrace_cover_rescaling e he m μ
  refine ⟨b,hb,fun ω χ hω hχ hε u => ?_⟩
  have hi : Continuous e.symm := ((Equiv.isHomeomorph_iff e.toEquiv).mp he).2
  have ho : Continuous χ := by
    rw [← hχ]
    exact hω.comp ((hi.comp continuous_subtype_val).subtype_mk _)
  rw [hc ω χ hχ, kpTraceProjectedFactor_centerAverage ι ε μ χ ho hι hε]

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
local notation "T" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "j" => WeilHilbertSymbol.kpTraceTwistedEquiv hζ c C.hc C.ρ C.hJ C.s C.hs v
local notation "κ" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ
local notation "H" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "εᵥ" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "Z" => Subgroup.center (D).cocycle.Extension
local notation "Ωᵥ" => kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs v
local notation "σ" => (D).localCocycle (.inl v)
local notation "W" => (T).Extension

variable [t : TopologicalSpace (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension]
  [IsTopologicalGroup (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension]
  [Fintype (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion)]

/-- The factor on the restricted product at a selected finite place. -/
def kpTraceSelectedFactor (b : ℝ≥0) (u : SchwartzBruhat W) : B → ℂ :=
  C.kpTraceFiniteCoverFactor v b (kpTraceProjectedFactor (inl T) (εᵥ).val u)

theorem kpTraceSelectedFactor_genuine (b : ℝ≥0) (u : SchwartzBruhat W)
    (a : rootsOfUnity n K) (x : B) :
    C.kpTraceSelectedFactor v b u (inl σ a * x) =
      (C.ε.val⁻¹ a : ℂ) * C.kpTraceSelectedFactor v b u x := by
  have he : j (inl σ a) = inl T (kpFinitePlaceCoefficientEquiv hζ v a) := map_inl C v a
  have hc : (εᵥ).val (kpFinitePlaceCoefficientEquiv hζ v a) = C.ε.val a := by
    simp only [kpFinitePlaceCoefficientCharacter, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply]
  simp only [kpTraceSelectedFactor, kpTraceFiniteCoverFactor, Pi.smul_apply, smul_eq_mul,
    Function.comp_apply, map_mul, he, kpTraceProjectedFactor,
    isAntiGenuine_antiGenuineProjection (inl T) (εᵥ).val u (kpFinitePlaceCoefficientEquiv hζ v a) (j x), hc, MonoidHom.inv_apply]
  rw [mul_left_comm]

theorem kpTraceSelectedFactor_elliptic (b : ℝ≥0) (u : SchwartzBruhat W)
    (hu : ∀ y, u y ≠ 0 → IsRegularElliptic (projection T y))
    (x : B) (hx : C.kpTraceSelectedFactor v b u x ≠ 0) : IsRegularElliptic x.right := by
  have hn : kpTraceProjectedFactor (inl T) (εᵥ).val u (j x) ≠ 0 := by
    intro h
    exact hx (by simp [kpTraceSelectedFactor,kpTraceFiniteCoverFactor,h])
  obtain ⟨a,ha⟩ := kpTraceProjectedFactor_support _ _ _ _ hn
  have h := hu _ ha
  rw [map_mul,projection_inl,one_mul] at h
  change IsRegularElliptic (j x).right at h
  rwa [WeilHilbertSymbol.kpTraceTwistedEquiv_right] at h

omit [IsTopologicalGroup W] [Fintype (rootsOfUnity n F)] in
private theorem twist_homeomorph (S : LocalSplitData (projection T)) (ht : S.topology = t) :
    letI := C.topology
    IsHomeomorph j := by
  have h := C.isHomeomorph_twisted v S
  rw [ht] at h
  exact h

/-- Local support, regularity and vanishing properties before central averaging. -/
theorem kpTraceSelectedFactor_properties [T2Space W] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace G] [MeasurableSpace Fˣ]
    (S : LocalSplitData (projection T)) (ht : S.topology = t)
    {μ : Measure Fˣ} {ν : Measure (Subgroup.center W)} {ω : Fˣ →* ℂˣ} (a b : ℝ≥0) :
    letI := C.topology
    ∀ {P Q : Prop} (d : KPComparisonPair (kpFinitePlace_natCast_ne_zero v) κ H c εᵥ μ ν ω P Q),
    d.HasEllipticSupport →
    let f := (a : ℂ) • (d.f : G → ℂ)
    let u := C.kpTraceSelectedFactor v b d.ft
    Continuous f ∧ HasCompactSupport f ∧ Continuous u ∧ HasCompactSupport u ∧
    (∀ y x, u (inl σ y * x) = (C.ε.val⁻¹ y : ℂ) * u x) ∧
    (Q → (∀ x, f x ≠ 0 → IsRegularElliptic x) ∧ ∀ x, u x ≠ 0 → IsRegularElliptic x.right) ∧
    (P → IsGLSupercuspForm f ∧ ∃ w : W → ℂ, u = w ∘ j ∧ IsCoverSupercuspForm T w) := by
  let := C.topology
  intro P Q d hd
  have hj : IsHomeomorph j := C.twist_homeomorph v S ht
  let U := kpTraceProjectedFactor (inl T) (εᵥ).val d.ft
  have hi : Continuous (j).symm := ((Equiv.isHomeomorph_iff (j).toEquiv).mp hj).2
  let e : B ≃ₜ W := { (j).toEquiv with continuous_toFun := hj.continuous, continuous_invFun := hi }
  refine ⟨continuous_const.smul d.f.continuous,
    d.f.hasCompactSupport.comp_left (mul_zero (a : ℂ)),continuous_const.smul (U.continuous.comp hj.continuous),
    (U.hasCompactSupport.comp_homeomorph e).comp_left (mul_zero (b : ℂ)),C.kpTraceSelectedFactor_genuine v b d.ft,?_,?_⟩
  · intro hQ
    refine ⟨fun x hx => (hd hQ).1 x (fun h0 => hx (by simp [h0])),
      C.kpTraceSelectedFactor_elliptic v b d.ft (hd hQ).2⟩
  · intro hP
    obtain ⟨hf,hu⟩ := d.supercusp hP
    have hU := kpTraceProjectedFactor_supercusp T S (kpFinitePlace_natCast_ne_zero v) ht (εᵥ).val d.ft hu
    refine ⟨?_,(b : ℂ) • (U : W → ℂ),rfl,?_⟩
    · intro I hI ρ hρ x y
      simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, hf I hI ρ hρ, mul_zero]
    · intro I hI N hm hn ρ hρ x y
      simp only [U, Pi.smul_apply, smul_eq_mul, integral_const_mul, hU I hI N hm hn ρ hρ, mul_zero]

/-- The measure multipliers can be fixed independently of the comparison pair. The
resulting tests satisfy the local requirements for the restricted tensor product. -/
theorem exists_kpTrace_selected_factors [T2Space W] [MeasurableSpace (Subgroup.center W)] [BorelSpace (Subgroup.center W)]
    [MeasurableSpace (Subgroup.center G)] [BorelSpace (Subgroup.center G)] [MeasurableSpace Fˣ] [BorelSpace Fˣ]
    [MeasurableSpace (Subgroup.center B)]
    (m : Measure (Subgroup.center G)) (p : Measure (Subgroup.center B))
    (μ : Measure Fˣ) (ν : Measure (Subgroup.center W))
    [m.IsHaarMeasure] [μ.IsHaarMeasure] [ν.IsHaarMeasure]
    (S : LocalSplitData (projection T)) (ht : S.topology = t) :
    letI := C.topology
    letI := C.group
    ∀ [T2Space B] [LocallyCompactSpace B] [SecondCountableTopology B]
      [BorelSpace (Subgroup.center B)] [p.IsHaarMeasure],
    ∃ a b : ℝ≥0, 0 < a ∧ 0 < b ∧
    ∀ (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ),
    IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω →
    ∀ (ω : Fˣ →* ℂˣ) (ξ : Subgroup.center G →* ℂˣ) (η : Subgroup.center B →* ℂˣ),
    (∀ z, ω z = centralIdeleCharacter K χ (kpPlaceIdeleInclusion (.inl v) z)) →
    (∀ z, ξ (scalarCenterContinuousEquiv (Nat.succ_pos r) z) = ω z) →
    Continuous η → η.comp (Subgroup.centerCongr (j).symm).toMonoidHom = Ωᵥ Ω →
    ∀ (f₀ : G → ℂ) (u₀ : SchwartzBruhat W),
    AreKPCentralAverageMatching (kpFinitePlace_natCast_ne_zero v) κ H c εᵥ μ ν ω f₀ u₀ →
    let f := (a : ℂ) • f₀
    let u := C.kpTraceSelectedFactor v b u₀
    let g := centerAverage m ξ f
    let z := centerAverage p η u
    g = glCentralAverage μ ω f₀ ∧ z = centerAverage ν (Ωᵥ Ω) u₀ ∘ j ∧ kpTraceFiniteMatch C v g z := by
  let := C.topology
  let := C.group
  intro _ _ _ _ _
  have hj : IsHomeomorph j := C.twist_homeomorph v S ht
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := LocalFieldTopology.generalLinear_secondCountableTopology F (r+1)
  obtain ⟨a,ha,hl⟩ := exists_kpTrace_scalar_rescaling (Nat.succ_pos r) m μ
  obtain ⟨b,hb,hc⟩ := projected_rescaling j hj p ν (inl T) (T).inl_mem_center (εᵥ).val
  refine ⟨a,b,ha,hb,fun χ Ω h ω ξ η hω hξ hηc hη f₀ u₀ hm => ?_⟩
  have hε := h.finite_coefficient hζ c C.hc C.ρ C.hJ C.s C.hs v C.ε.property
  have hz : centerAverage p η (C.kpTraceSelectedFactor v b u₀) = centerAverage ν (Ωᵥ Ω) u₀ ∘ j :=
    hc η _ hηc hη hε u₀
  refine ⟨hl ξ ω hξ f₀,hz,?_⟩
  · rw [hl ξ ω hξ f₀,hz]
    exact kpTraceFiniteMatch.of_centralAverage C v hm hε
      (fun z hz => (h.finite_power hζ c C.hc C.ρ C.hJ C.s C.hs v z hz).trans (hω z).symm)

end KPTraceCoverData
end Langlands.KazhdanPatterson
