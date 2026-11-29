import Langlands.Global.AdelicNormOneEnvelopingAdjoint
import Langlands.Global.AdelicEisensteinCenterMonicEquation
import Langlands.Automorphic.GroupSchemeFormDifferential
import Langlands.Automorphic.GroupSchemeAutomorphicUniformGrowthProof
import Langlands.Automorphic.GroupSchemeAutomorphicLeftTranslation

/-! # Norm-one orthogonality from a varying monic central equation -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter
open scoped CategoryTheory.MonObj Classical Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints InfiniteAdelicGroupPoints Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

local notation "A" => AdelicGroupPoints F G
local notation "U" => AdelicEnvelopingAlgebra F G hsmooth
local notation "Z" => AdelicEnvelopingCenter F G hsmooth
local notation "Forms" => FinitePlotSmoothRationalFunctions F G
local notation "Ev" => finitePlotSmoothEvaluation F G
local notation "Act" => adelicEnvelopingAction F G hsmooth hcalc
local notation "ActZ" => adelicCenterAction F G hsmooth hcalc

local instance : AddCommGroup Forms := Module.addCommMonoidToAddCommGroup ℂ

/-- Every actual differential preserves a scalar left translation equation. -/
theorem adelicEnvelopingAction_leftCovariance (g : Forms) (a : U) (z : A) (c : ℂ)
    (h : ∀ x, Ev g (z * x) = c * Ev g x) :
    ∀ x, Ev (Act a g) (z * x) = c * Ev (Act a g) x := by
  intro x
  let y := infinite F G x
  let b := finite F G x
  let v := infinite F G z
  let b' := finite F G z * b
  let slice := fun b₀ => finitePlotSmoothSlice F G b₀
  have hPair (y₀ : InfiniteAdelicGroupPoints F G) : pair F G (v * y₀) b' = z * pair F G y₀ b := by
    conv_rhs => rw [← pair_projections F G z, pair_mul]
  have heq : plotSmoothLeftTranslation F G v (slice b' g) = c • slice b g := by
    apply Subtype.ext
    funext y₀
    change (finitePlotSmoothSlice F G b' g).val (v * y₀) = c * (finitePlotSmoothSlice F G b g).val y₀
    rw [finitePlotSmoothSlice_apply, finitePlotSmoothSlice_apply, hPair]
    exact h _
  have hDiff := congrArg (plotSmoothEnvelopingAction F G hsmooth hcalc a) heq
  rw [plotSmoothEnvelopingAction_leftTranslation hcalc, map_smul] at hDiff
  change plotSmoothLeftTranslation F G v (plotSmoothEnvelopingAction F G hsmooth hcalc a (slice b' g)) =
    c • plotSmoothEnvelopingAction F G hsmooth hcalc a (slice b g) at hDiff
  have hval := congrArg (fun s : InfinitePlotSmoothFunctions F G => s.val y) hDiff
  change (plotSmoothEnvelopingAction F G hsmooth hcalc a (finitePlotSmoothSlice F G b' g)).val (v * y) =
    c * (plotSmoothEnvelopingAction F G hsmooth hcalc a (finitePlotSmoothSlice F G b g)).val y at hval
  rw [← finitePlotSmoothSlice_envelopingAction, ← finitePlotSmoothSlice_envelopingAction,
    finitePlotSmoothSlice_apply, finitePlotSmoothSlice_apply, hPair, pair_projections] at hval
  exact hval

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {N : ℕ} (rho : MatrixRepresentation G (Fin N)) (K : Subgroup (AdelicGroupPoints F G))

local notation "K∞" => K.comap (ofInfinite F G).toMonoidHom
local notation "form" => IsAutomorphicFunctionOn F G hsmooth hcalc (rationalSubgroup F G) K∞ rho
local notation "Q" => NormOneRationalQuotient F G
local notation "dG" => normOneRationalQuotientHaarMeasure F G
local notation "rep" => fun q : Q => (q.out : normOneSubgroup F G).val
local notation "Zₛ" => RestrictionSplitCentre.canonicalSubgroup F G
local notation "τ" => fun q : Q => rationalLogHeight F G rho (normOneQuotientInclusion F G q)

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
set_option maxHeartbeats 1200000 in
private theorem envelopes_automorphic (hG : IsConnectedReductive G) (hK : IsMaximalCompactSubgroup F G K)
    (hρ : IsClosedSubgroup rho) (hN : 0 < N) (g : Forms) (hg : form (Ev g)) (a : U) :
    form (Ev (Act a g)) := by
  let R := uniformAdelicAutomorphicSubrepresentation F G K∞ rho hsmooth hcalc hG hρ
    hK.isMaximalCompact_comap_ofInfinite hN
  have hg' : IsAdelicAutomorphicForm F G K∞ rho hsmooth hcalc g :=
    (isAutomorphicFunctionOn_evaluate_iff F G hsmooth hcalc rho K∞ g).mp hg
  have hU : HasAdelicUniformModerateGrowth F G rho hsmooth hcalc g :=
    adelicAutomorphicUniformGrowth F G K∞ rho hsmooth hG hρ hK.isMaximalCompact_comap_ofInfinite hN g hg'
  have hR : g ∈ R :=
    (mem_uniformAdelicAutomorphicSubrepresentation_iff F G hsmooth hcalc K∞ rho hG hρ
      hK.isMaximalCompact_comap_ofInfinite hN g).mpr ⟨hg'.1, hg'.2.1, hU⟩
  have ha : Act a g ∈ R :=
    actualAdelicEnvelopingAction_mem_uniformAutomorphic F G hsmooth hcalc K∞ rho hG hρ
      hK.isMaximalCompact_comap_ofInfinite hN a g hR
  apply (isAutomorphicFunctionOn_evaluate_iff F G hsmooth hcalc rho K∞ _).mpr
  exact (mem_adelicAutomorphicSubrepresentation F G K∞ rho hsmooth hcalc hG hρ
    hK.isMaximalCompact_comap_ofInfinite hN _).mp ha.1

set_option maxHeartbeats 2000000 in
/-- All logarithmic square-integrable moments of a split-centre unitary test pass to its
actual enveloping derivatives. -/
theorem normOneEnvelopingDerivativeLogMoments (hG : IsConnectedReductive G)
    (hK : IsMaximalCompactSubgroup F G K) (hρ : IsClosedSubgroup rho) (hN : 0 < N)
    (g : Forms) (hg : form (Ev g))
    (hCov : ∀ z : Zₛ, ∀ x : A, ‖Ev g (z.val * x)‖ = ‖Ev g x‖)
    (m : ℕ) (hm : MemLp (fun q => normOneRationalRestriction (Ev g) q * ((τ q : ℝ) : ℂ) ^ m) 2 dG)
    (a : U) : MemLp (fun q => normOneRationalRestriction (Ev (Act a g)) q * ((τ q : ℝ) : ℂ) ^ m) 2 dG := by
  let L : U →ₗ[ℂ] (Q → ℂ) :=
    { toFun := fun a q => Ev (Act a g) (rep q) * ((τ q : ℝ) : ℂ) ^ m
      map_add' a b := by
        funext q
        simp only [map_add, LinearMap.add_apply, Pi.add_apply, add_mul]
      map_smul' c a := by
        funext q
        simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc] }
  change MemLp (L a) 2 dG
  have hspan : a ∈ Submodule.span ℂ (range (adelicDirectionalWordEnveloping hsmooth)) := by
    rw [span_adelicDirectionalWordEnveloping]
    exact Submodule.mem_top
  induction hspan using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨w, rfl⟩ := ha
    let a := adelicDirectionalWordEnveloping hsmooth w
    have ha := envelopes_automorphic hsmooth hcalc rho K hG hK hρ hN g hg a
    obtain ⟨b, hb, hbnd⟩ := normOneWeightedDerivativeMajorant rho hsmooth hcalc K hG hK
      (Ev g) hg hCov m hm w {1} isCompact_singleton
    have hτ : Measurable τ := (measurable_rationalLogHeight rho).comp
      (continuous_normOneQuotientInclusion F G).measurable
    have hA := continuous_normOneRationalRestriction ha.2.1.1 ha.1
    refine hb.mono' (hA.aestronglyMeasurable.mul ((Complex.measurable_ofReal.comp hτ).pow_const _).aestronglyMeasurable) ?_
    filter_upwards [hbnd] with q hq
    have hτ0 : 0 ≤ τ q := zero_le_one.trans (one_le_rationalLogHeight rho _)
    change ‖evaluate F G (Act a g).val (rep q) * ((τ q : ℝ) : ℂ) ^ m‖ ≤ b q
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hτ0, show a = adelicDirectionalWordEnveloping hsmooth w from rfl,
      evaluate_adelicDirectionalWordEnveloping]
    change ‖adelicIteratedDirectionalValue hsmooth w (Ev g) (rep q)‖ * τ q ^ m ≤ b q
    simpa only [mul_one] using hq 1 (mem_singleton 1)
  | zero => rw [map_zero]; exact MemLp.zero
  | add a b _ _ ha hb => rw [map_add]; exact ha.add hb
  | smul c a _ ha => rw [map_smul]; exact ha.const_smul c

/-- A locally uniformly tempered family with the same unitary split-central character as a
weighted test has zero norm-one pairing if its monic central scalar varies injectively. -/
def NormOneMonicPairingOrthogonalityStatement : Prop :=
  IsConnectedReductive G → IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho → 0 < N →
  ∀ (C : Set ℝ), C ∈ 𝓝 (0 : ℝ) → ∀ (f : ℝ → Forms) (g : Forms),
    (∀ t ∈ C, form (Ev (f t))) → form (Ev g) →
    HasUniformSiegelTemperedBound rho (fun t : C => Ev (f t.val)) →
    (∀ x : A, ContinuousOn (fun t => Ev (f t) x) C) →
    ∀ ξ : Zₛ → ℂ, (∀ z, ‖ξ z‖ = 1) →
      (∀ t ∈ C, ∀ z : Zₛ, ∀ x : A, Ev (f t) (z.val * x) = ξ z * Ev (f t) x) →
      (∀ z : Zₛ, ∀ x : A, Ev g (z.val * x) = ξ z * Ev g x) →
      (∀ m : ℕ, MemLp (fun q => normOneRationalRestriction (Ev g) q * ((τ q : ℝ) : ℂ) ^ m) 2 dG) →
      ∀ (n : ℕ) (z : Fin n → Z) (κ : ℝ → ℂ), Function.Injective κ →
        (∀ t ∈ C, Act (monicCenterOperator hsmooth z (κ t)) (f t) = 0) →
        let integrand (q : Q) := Ev (f 0) (rep q) * starRingEnd ℂ (Ev g (rep q))
        Integrable integrand dG ∧ ∫ q, integrand q ∂dG = 0

private def normOneFormPairing (e g : Forms) (q : Q) : ℂ :=
  Ev e (rep q) * starRingEnd ℂ (Ev g (rep q))

local notation "J" => normOneFormPairing (F := F) (G := G)

set_option maxHeartbeats 4000000 in
theorem normOneMonicPairingOrthogonality : NormOneMonicPairingOrthogonalityStatement hsmooth hcalc rho K := by
  intro hG hK hρ hN C hC f g hf hg hTemp hCont ξ hξ hFC hGC hMoments n z κ hκ hMonic integrand
  let orb := adelicCenterOrbitMap F G hsmooth hcalc g
  let V := LinearMap.range orb
  have hgForm := (isAutomorphicFunctionOn_evaluate_iff F G hsmooth hcalc rho K∞ g).mp hg
  let : FiniteDimensional ℂ V := by
    change Module.Finite ℂ (LinearMap.range (adelicCenterOrbitMap F G hsmooth hcalc g))
    rw [← adelicCenterOrbitSpan_eq_range]
    exact hgForm.2.1
  let v₀ : V := ⟨g, 1, by change ActZ 1 g = g; rw [map_one, Module.End.one_apply]⟩
  let Zaction (a : Z) : Module.End ℂ V := (ActZ a).restrict (p := V) (q := V) (by
    rintro w ⟨b, rfl⟩
    exact ⟨a * b, by change ActZ (a * b) g = ActZ a (ActZ b g); rw [map_mul, Module.End.mul_apply]⟩)
  have hVAuto (v : V) : form (Ev v.val) := by
    obtain ⟨a, ha⟩ := v.property
    rw [← ha]
    exact envelopes_automorphic hsmooth hcalc rho K hG hK hρ hN g hg a.val
  have hVCov (v : V) (a : Zₛ) (x : A) : Ev v.val (a.val * x) = ξ a * Ev v.val x := by
    obtain ⟨b, hb⟩ := v.property
    rw [← hb]
    exact adelicEnvelopingAction_leftCovariance hsmooth hcalc g b.val a.val (ξ a) (hGC a) x
  have hGM (a : Zₛ) (x : A) : ‖Ev g (a.val * x)‖ = ‖Ev g x‖ := by rw [hGC, norm_mul, hξ, one_mul]
  have hVMoments (v : V) (m : ℕ) : MemLp (fun q => normOneRationalRestriction (Ev v.val) q * ((τ q : ℝ) : ℂ) ^ m) 2 dG := by
    obtain ⟨b, hb⟩ := v.property
    rw [← hb]
    exact normOneEnvelopingDerivativeLogMoments hsmooth hcalc rho K hG hK hρ hN g hg hGM m (hMoments m) b.val
  have hT (t : ℝ) (ht : t ∈ C) : HasUniformSiegelTemperedBound rho (fun _ : Unit => Ev (f t)) := by
    obtain ⟨m, hm⟩ := hTemp
    refine ⟨m, fun T i ν T₀ j hSetup v Ω hΩ => ?_⟩
    obtain ⟨B, hB⟩ := hm T i ν T₀ j hSetup v Ω hΩ
    exact ⟨B, fun _ => hB ⟨t, ht⟩⟩
  have hAdj (t : ℝ) (ht : t ∈ C) (v : V) := normOneEnvelopingAdjoint hsmooth rho hcalc K
    hG hK hρ (f t) v.val (hf t ht) (hVAuto v) (hT t ht) ξ hξ (hFC t ht) (hVCov v) (hVMoments v)
  have hI (t : ℝ) (ht : t ∈ C) (u a : U) (v : V) : Integrable (J (Act u (f t)) (Act a v.val)) dG :=
    (hAdj t ht v).1 u a
  have hI₀ (t : ℝ) (ht : t ∈ C) (v : V) : Integrable (J (f t) v.val) dG := by
    simpa only [map_one, Module.End.one_apply] using hI t ht 1 1 v
  let L₀ (t : ℝ) (ht : t ∈ C) : Module.Dual ℂ V :=
    { toFun := fun v => starRingEnd ℂ (∫ q, J (f t) v.val q ∂dG)
      map_add' v w := by
        have heq : J (f t) (v + w).val = fun q => J (f t) v.val q + J (f t) w.val q := by
          funext q
          simp only [normOneFormPairing, Submodule.coe_add, map_add, Pi.add_apply, mul_add]
        rw [heq, integral_add (hI₀ t ht v) (hI₀ t ht w), map_add]
      map_smul' c v := by
        have heq : J (f t) (c • v).val = fun q => starRingEnd ℂ c * J (f t) v.val q := by
          funext q
          simp only [normOneFormPairing, Submodule.coe_smul, map_smul, Pi.smul_apply, smul_eq_mul, map_mul]
          ring
        rw [heq, integral_const_mul, map_mul]
        simp only [starRingEnd_apply, star_star, RingHom.id_apply, smul_eq_mul] }
  let L (t : ℝ) : Module.Dual ℂ V := if ht : t ∈ C then L₀ t ht else 0
  let B (i : Fin n) : Module.End ℂ V := Zaction (adelicCenterAdjoint hsmooth (z i))
  have hRel (t : ℝ) (ht : t ∈ C) (v : V) :
      (starRingEnd ℂ (κ t)) ^ n * L t v + ∑ i : Fin n, (starRingEnd ℂ (κ t)) ^ i.val * L t (B i v) = 0 := by
    let D : U →ₗ[ℂ] ℂ :=
      { toFun := fun a => ∫ q, J (Act a (f t)) v.val q ∂dG
        map_add' a b := by
          have heq : J (Act (a + b) (f t)) v.val = fun q => J (Act a (f t)) v.val q + J (Act b (f t)) v.val q := by
            funext q
            simp only [normOneFormPairing, map_add, LinearMap.add_apply, Pi.add_apply, add_mul]
          rw [heq, integral_add]
          · simpa only [map_one, Module.End.one_apply] using hI t ht a 1 v
          · simpa only [map_one, Module.End.one_apply] using hI t ht b 1 v
        map_smul' c a := by
          have heq : J (Act (c • a) (f t)) v.val = fun q => c * J (Act a (f t)) v.val q := by
            funext q
            simp only [normOneFormPairing, map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
          rw [heq, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
    have hz : D (monicCenterOperator hsmooth z (κ t)) = 0 := by
      change ∫ q, J (Act (monicCenterOperator hsmooth z (κ t)) (f t)) v.val q ∂dG = 0
      simp only [hMonic t ht, normOneFormPairing, map_zero, Pi.zero_apply, zero_mul, integral_zero]
    have hD₁ : starRingEnd ℂ (D 1) = L t v := by
      simp only [L, dite_eq_left ht]
      change starRingEnd ℂ (∫ q, J (Act 1 (f t)) v.val q ∂dG) = _
      rw [map_one, Module.End.one_apply]
      rfl
    have hDz (i : Fin n) : starRingEnd ℂ (D (z i).val) = L t (B i v) := by
      simp only [L, dite_eq_left ht]
      change starRingEnd ℂ (∫ q, J (Act (z i).val (f t)) v.val q ∂dG) =
        starRingEnd ℂ (∫ q, J (f t) (Act (adelicEnvelopingAdjoint hsmooth (z i).val) v.val) q ∂dG)
      congr 1
      simpa only [normOneFormPairing, map_one, Module.End.one_apply] using (hAdj t ht v).2 (z i).val
    simp only [monicCenterOperator, map_add, map_sum, map_smul, smul_eq_mul] at hz
    simpa only [map_add, map_sum, map_mul, map_pow, map_zero, hD₁, hDz] using congrArg (starRingEnd ℂ) hz
  have hContinuous : ContinuousAt (fun t => L t v₀) 0 := by
    obtain ⟨_, _, _, _, hKnt⟩ := normOneTemperedPairingBounds rho (fun t => Ev (f t)) hG hρ C
      (fun t ht => (hf t ht).2.1.1) (fun t ht => (hf t ht).1) hCont hTemp
      (normOneRationalRestriction (Ev g)) hMoments {1} isCompact_singleton
    have hc : ContinuousOn (fun t => ∫ q, J (f t) g q ∂dG) C := by
      simpa only [mul_one, normOneRationalRestriction, normOneFormPairing] using hKnt 1 (mem_singleton 1)
    refine ((Complex.continuous_conj.comp_continuousOn hc).congr (fun t ht => ?_)).continuousAt hC
    simp only [L, dite_eq_left ht]
    rfl
  have h0 := mem_of_mem_nhds hC
  have hConj : Function.Injective (starRingEnd ℂ : ℂ → ℂ) := Complex.conjCLE.injective
  have hNear₀ : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t ∈ C := hC
  have hNear : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), t ∈ C := hNear₀.filter_mono nhdsWithin_le_nhds
  have hZero := monicCenterPairingSeparation n B (fun t => starRingEnd ℂ (κ t)) L
    (hConj.comp hκ) (hNear.mono fun t ht v => hRel t ht v) v₀ hContinuous
  have hFinal : starRingEnd ℂ (∫ q, J (f 0) g q ∂dG) = 0 := by
    simp only [L, dite_eq_left h0] at hZero
    exact hZero
  exact ⟨hI₀ 0 h0 v₀, hConj (hFinal.trans (map_zero (starRingEnd ℂ)).symm)⟩

end Langlands.Global
