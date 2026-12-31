import Langlands.Stabilization.Local.WeightedPadic.CharacterReduction
import Langlands.Representation.Plancherel.CompactInductionGeneration
import Langlands.Representation.Smooth.FixedVectors.FiniteTypes
import Langlands.Representation.Hecke.IntegratedConvolution
import Langlands.Representation.Hecke.NormalizedIndicator
import Langlands.BaseChange.Unitary.SimilitudeGroupTopology
import Langlands.HarmonicAnalysis.Distribution.LocallyIntegrableGluing
import Langlands.HarmonicAnalysis.Distribution.WeightedDensity

/-! # From local twisted distribution densities to equivariant trace functions -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion
open GroupScheme Endoscopy.SimultaneousTransfer HarmonicAnalysis BaseChange Hecke.TestFunction
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F)

omit [CharZero F] in
private theorem trace_level (τ : TemperedOmega.{u} M) :
    ∃ (K : OpenSubgroup (rationalPoints M.G)) (hK : IsCompact (K : Set (rationalPoints M.G))),
      ∀ f : SchwartzBruhat (rationalPoints M.G),
        (∀ g, convolution M.D.dg f (leftTranslate g (subgroupIndicator K hK)) = 0) →
          τ.trace f = 0 := by
  let : NonarchimedeanGroup (rationalPoints M.G) :=
    BaseChange.Unitary.nonarchimedeanGroup_of_totallyDisconnected
  obtain ⟨n, v, hv⟩ := Plancherel.exists_orbit_generators τ.π τ.length
  obtain ⟨K, hK, -, hfix⟩ := exists_compactOpen_fixing_finite τ.π.representation
    τ.admissible.1 v Set.univ Filter.univ_mem
  refine ⟨K, hK, fun f hf => ?_⟩
  have hzero : Hecke.integratedAction M.D.dg τ.π.representation τ.admissible.1 f = 0 := by
    apply LinearMap.ext
    intro w
    apply LinearMap.mem_ker.mp
    refine Submodule.span_le.mpr ?_ (hv w)
    rintro _ ⟨⟨g, i⟩, rfl⟩
    apply LinearMap.mem_ker.mpr
    have h := Hecke.integratedAction_convolution M.D.dg τ.π.representation τ.admissible.1
      f (leftTranslate g (subgroupIndicator K hK)) (v i)
    rw [hf, map_zero, LinearMap.zero_apply, Hecke.integratedAction_leftTranslate,
      Hecke.integratedAction_subgroupIndicator_of_fixed _ _ _ K hK (hfix i),
      map_smul, map_smul] at h
    exact (smul_eq_zero.mp h.symm).resolve_left
      (Hecke.HeckeAlgebra.compactOpen_complex_mass_ne_zero M.D.dg K hK)
  refine (twistedDistribution_apply M.D.dg τ.π.representation τ.admissible τ.A.toLinearMap f).trans ?_
  refine Eq.trans (congrArg FiniteRankEnd.trace ?_) (map_zero FiniteRankEnd.trace)
  apply Subtype.ext
  change (Hecke.integratedAction M.D.dg τ.π.representation τ.admissible.1 f).comp _ = 0
  rw [hzero, LinearMap.zero_comp]

omit [CharZero F] in
private theorem conj_preserving (x : rationalPoints M.G) :
    MeasurePreserving ((rationalTwist M.α).conj x) M.D.dg M.D.dg := by
  let : M.D.dg.IsMulRightInvariant := by
    refine ⟨fun g => ?_⟩
    have h1 : Measure.modularCharacterFun g = 1 :=
      HarishChandraSchwartz.rationalPoints_modularCharacter_eq_one M.D.reductive g
    rw [Measure.map_right_mul_eq_modularCharacterFun_smul, h1, one_smul]
  exact (measurePreserving_mul_right M.D.dg (rationalPoints.map M.α.hom x)).comp
    (measurePreserving_mul_left M.D.dg x⁻¹)

omit [CharZero F] in
private theorem conj_embedding (x : rationalPoints M.G) :
    MeasurableEmbedding ((rationalTwist M.α).conj x) :=
  ((Homeomorph.mulLeft x⁻¹).trans
    (Homeomorph.mulRight (rationalPoints.map M.α.hom x))).measurableEmbedding

omit [CharZero F] in
private theorem conj_integral (x : rationalPoints M.G) (f : SchwartzBruhat (rationalPoints M.G))
    (d : rationalPoints M.G → ℂ) :
    (∫ y, pullback (twistedConjugationHomeomorph (rationalPoints.map M.α.hom) x) f y * d y
      ∂M.D.dg) = ∫ y, f y * d ((rationalTwist M.α).conj x y) ∂M.D.dg := by
  rw [← (conj_preserving M x).integral_comp (conj_embedding M x)
    (fun y => pullback (twistedConjugationHomeomorph (rationalPoints.map M.α.hom) x) f y * d y)]
  apply integral_congr_ae
  filter_upwards with y
  change f (x * (x⁻¹ * y * rationalPoints.map M.α.hom x) * (rationalPoints.map M.α.hom x)⁻¹) *
    d ((rationalTwist M.α).conj x y) = _
  simp only [← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right]

private theorem measurable_density_of_local {X : Type} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [TotallyDisconnectedSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (m : Measure X) (T : Distribution X)
    (hl : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ d : X → ℂ,
      LocallyIntegrableOn d U m ∧ ∀ f : SchwartzBruhat X, Function.support (f : X → ℂ) ⊆ U →
        T f = ∫ y, f y * d y ∂m) :
    ∃ d : X → ℂ, Measurable d ∧ LocallyIntegrable d m ∧
      ∀ f : SchwartzBruhat X, T f = ∫ y, f y * d y ∂m := by
  have h := Distribution.exists_locallyIntegrableDensity_of_locally X
    (fun _ : Unit => m) (fun _ => T) ∅ (by
      intro p
      obtain ⟨U, hU, hpU, d, hd⟩ := hl p
      exact ⟨U, hU, hpU, d, fun _ => hd, fun y hy => (Set.notMem_empty _ hy.2).elim⟩)
  obtain ⟨d, hd, -⟩ := h
  obtain ⟨hi, htrace⟩ := hd ()
  obtain ⟨g, hm, he⟩ := hi.aestronglyMeasurable
  refine ⟨g, hm.measurable, hi.congr he, fun f => ?_⟩
  rw [htrace]
  exact integral_congr_ae (he.mono fun y hy => congrArg (f y * ·) hy)

private theorem local_transport {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (m : Measure X) (T : Distribution X) (p : X) (C : X → X) (H : X ≃ₜ X)
    (hc : Continuous C) (hCH : ∀ y, C (H y) = y) (hpC : MeasurePreserving C m m)
    (w : ℂˣ) (hcT : ∀ f, T (pullback H f) = (w : ℂ) * T f)
    (hint : ∀ (f : SchwartzBruhat X) (d : X → ℂ),
      (∫ y, pullback H f y * d y ∂m) = ∫ y, f y * d (C y) ∂m)
    (U : Set (X)) (hU : IsOpen U) (hxU : C p ∈ U)
    (d : X → ℂ) (hd : Integrable d m)
    (hdT : ∀ f : SchwartzBruhat (X),
      Function.support (f : X → ℂ) ⊆ U → T f = ∫ y, f y * d y ∂m) :
    ∃ V : Set (X), IsOpen V ∧ p ∈ V ∧ ∃ a : X → ℂ,
      LocallyIntegrableOn a V m ∧ ∀ f : SchwartzBruhat (X),
        Function.support (f : X → ℂ) ⊆ V → T f = ∫ y, f y * a y ∂m := by
  refine ⟨C ⁻¹' U, hU.preimage hc, hxU, fun y => (w : ℂ)⁻¹ * d (C y),
    ?_, ?_⟩
  · exact ((hpC.integrable_comp_of_integrable hd).const_mul
      (w : ℂ)⁻¹).locallyIntegrable.locallyIntegrableOn _
  · intro f hf
    have hp : Function.support (pullback H f : X → ℂ) ⊆ U := by
      intro y hy
      have hm : C (H y) ∈ U := hf (show H y ∈ Function.support (f : X → ℂ) from hy)
      rwa [hCH] at hm
    have h := hdT (pullback H f) hp
    rw [hcT, hint f d] at h
    calc
      T f = (w : ℂ)⁻¹ * (∫ y, f y * d (C y) ∂m) := by
        rw [← h, ← mul_assoc, inv_mul_cancel₀ w.ne_zero, one_mul]
      _ = _ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun y => mul_left_comm _ _ _)

set_option maxHeartbeats 800000 in
private theorem global_density (hs : SemisimpleSpecialization) (ha : AdmissibleLocalDensity)
    (hω : AdmissibleCharacter M) (τ : TemperedOmega.{u} M) :
    ∃ d : rationalPoints M.G → ℂ, Measurable d ∧ LocallyIntegrable d M.D.dg ∧
      ∀ f : SchwartzBruhat (rationalPoints M.G), τ.trace f = ∫ y, f y * d y ∂M.D.dg := by
  have hlocal := ha M hω τ.trace τ.trace_pullback (trace_level M τ)
  apply measurable_density_of_local M.D.dg τ.trace
  intro p
  obtain ⟨s, hscl, hsem⟩ := hs M.G M.D.reductive M.α M.D.finiteOrder p
  obtain ⟨U, hU, hsU, d, hd, hdT⟩ := hlocal s hsem
  obtain ⟨_, hxU, x, rfl⟩ := mem_closure_iff.mp hscl U hU hsU
  refine local_transport M.D.dg τ.trace p ((rationalTwist M.α).conj x)
    (twistedConjugationHomeomorph (rationalPoints.map M.α.hom) x)
    ((continuous_const.mul continuous_id).mul continuous_const) ?_ (conj_preserving M x)
    (M.D.ω x) (τ.trace_pullback x) (conj_integral M x) U hU hxU d hd hdT
  intro y
  change x⁻¹ * (x * y * (rationalPoints.map M.α.hom x)⁻¹) * rationalPoints.map M.α.hom x = y
  simp only [← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right]

omit [CharZero F] in
private theorem density_covariant_ae (τ : TemperedOmega.{u} M)
    (d : rationalPoints M.G → ℂ) (hd : LocallyIntegrable d M.D.dg)
    (ht : ∀ f : SchwartzBruhat (rationalPoints M.G), τ.trace f = ∫ y, f y * d y ∂M.D.dg)
    (x : rationalPoints M.G) :
    ∀ᵐ y ∂M.D.dg, d ((rationalTwist M.α).conj x y) = (M.D.ω x : ℂ) * d y := by
  let C := (rationalTwist M.α).conj x
  have hc : Continuous C := (continuous_const.mul continuous_id).mul continuous_const
  have hi : LocallyIntegrable (d ∘ C) M.D.dg := by
    intro y
    obtain ⟨U, hu, hi⟩ := hd (C y)
    exact ⟨C ⁻¹' U, hc.continuousAt.preimage_mem_nhds hu,
      ((conj_preserving M x).integrableOn_comp_preimage (conj_embedding M x)).mpr hi⟩
  have he : d ∘ C =ᵐ[M.D.dg.restrict Set.univ] (M.D.ω x : ℂ) • d := by
    refine Distribution.ae_eq_of_density_eq_on_open isOpen_univ hi (hd.smul _) ?_
    intro f _
    have h := τ.trace_pullback x f
    rw [ht, ht, conj_integral, ← integral_const_mul] at h
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, C]
    convert h using 1
    · exact integral_congr_ae (Filter.Eventually.of_forall fun y => mul_comm _ _)
    · exact integral_congr_ae (Filter.Eventually.of_forall fun y => by simp only [mul_assoc, mul_comm (d y)])
  rw [Measure.restrict_univ] at he
  exact he

omit [CharZero F] in
private theorem equivariant_version (d : rationalPoints M.G → ℂ) (hm : Measurable d)
    (he : ∀ x, ∀ᵐ y ∂M.D.dg, d ((rationalTwist M.α).conj x y) = (M.D.ω x : ℂ) * d y) :
    ∃ Θ : rationalPoints M.G → ℂ, d =ᵐ[M.D.dg] Θ ∧
      ∀ y x, Θ ((rationalTwist M.α).conj x y) = (M.D.ω x : ℂ) * Θ y := by
  classical
  let C := (rationalTwist M.α).conj
  let P (y : rationalPoints M.G) (c : ℂ) := ∀ᵐ x ∂M.D.dg, d (C x y) = (M.D.ω x : ℂ) * c
  have hP : ∀ᵐ y ∂M.D.dg, P y (d y) := by
    have hθ : Continuous (rationalPoints.map M.α.hom) :=
      Langlands.AlgebraicGeometry.PointTopology.continuous_rationalPointMap F M.α.hom.hom.hom
    have hc : Continuous (fun z : rationalPoints M.G × rationalPoints M.G => C z.1 z.2) :=
      (continuous_fst.inv.mul continuous_snd).mul (hθ.comp continuous_fst)
    refine (Measure.ae_ae_comm («μ» := M.D.dg) (ν := M.D.dg)
      (p := fun x y => d (C x y) = (M.D.ω x : ℂ) * d y) ?_).mp
        (Filter.Eventually.of_forall he)
    exact measurableSet_eq_fun (hm.comp hc.measurable)
      ((M.D.continuous.measurable.comp measurable_fst).mul (hm.comp measurable_snd))
  have move (y g : rationalPoints M.G) (c : ℂ) (h : P y c) : P (C g y) ((M.D.ω g : ℂ) * c) := by
    have ht := (measurePreserving_mul_left M.D.dg g).quasiMeasurePreserving.ae h
    filter_upwards [ht] with x hx
    change d (C (g * x) y) = (M.D.ω (g * x) : ℂ) * c at hx
    dsimp only [C] at hx ⊢
    rw [(rationalTwist M.α).conj_mul, map_mul, Units.val_mul, mul_comm (M.D.ω g : ℂ),
      mul_assoc] at hx
    exact hx
  let Θ (y : rationalPoints M.G) := if h : ∃ c, P y c then h.choose else 0
  have value (y : rationalPoints M.G) (c : ℂ) (h : P y c) : Θ y = c := by
    have hex : ∃ b, P y b := ⟨c, h⟩
    dsimp only [Θ]
    rw [dite_eq_left hex]
    obtain ⟨x, hx, hy⟩ := (Filter.Eventually.and hex.choose_spec h).exists
    exact mul_left_cancel₀ (M.D.ω x).ne_zero (hx.symm.trans hy)
  refine ⟨Θ, hP.mono (fun y hy => (value y _ hy).symm), fun y g => ?_⟩
  by_cases h : ∃ c, P y c
  · obtain ⟨c, hc⟩ := h
    rw [value y c hc]
    exact value _ _ (move y g c hc)
  · have h' : ¬ ∃ c, P (C g y) c := by
      rintro ⟨c, hc⟩
      have hback := move (C g y) g⁻¹ c hc
      have hgy : C g⁻¹ (C g y) = y := by
        dsimp only [C]
        rw [← (rationalTwist M.α).conj_mul, mul_inv_cancel]
        change (1 : rationalPoints M.G)⁻¹ * y * rationalPoints.map M.α.hom 1 = y
        rw [inv_one, one_mul, map_one, mul_one]
      rw [hgy] at hback
      exact h ⟨_, hback⟩
    change Θ (C g y) = _
    dsimp only [Θ]
    rw [dite_eq_right h', dite_eq_right h, mul_zero]

theorem characterReduction : CharacterReduction.{u} := by
  intro hs ha F _ _ _ _ _ M hω τ
  obtain ⟨d, hm, hi, ht⟩ := global_density M hs ha hω τ
  obtain ⟨Θ, he, hcov⟩ := equivariant_version M d hm (density_covariant_ae M τ d hi ht)
  refine ⟨Θ, fun p x => hcov p.val x, fun f => ?_⟩
  have h : (fun y => f y * d y) =ᵐ[M.D.dg] (fun y => Θ y * f y) := by
    filter_upwards [he] with y hy
    rw [hy, mul_comm]
  exact ⟨(hi.integrable_smul_left_of_hasCompactSupport f.continuous f.hasCompactSupport).congr h,
    (ht f).trans (integral_congr_ae h)⟩

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion
