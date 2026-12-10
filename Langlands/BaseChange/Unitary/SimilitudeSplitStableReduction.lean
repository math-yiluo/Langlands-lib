import Batteries.Tactic.OpenPrivate
import Langlands.BaseChange.Unitary.SimilitudeSplitTensorMatching
import Langlands.BaseChange.Unitary.SimilitudeRegularFundamentalLemma

open private centralizerIdEquiv from Langlands.BaseChange.Unitary.SimilitudeRegularFundamentalLemma

/-! # The stable orbital comparison for finite sums of split concordant tensors -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Topology Langlands.TraceFormula Langlands.QuotientIntegration
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.JacquetLanglands (IsRegularSemisimple)
open Langlands.Shimura.KottwitzLocal (ConjugacyRepresentatives)

namespace Langlands.BaseChange.Unitary

attribute [local instance high] SimilitudeModel.borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace leftQuotient_borelSpace

private local instance subgroupBorelSpace {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) : BorelSpace H := Subtype.borelSpace _

private local instance subgroupMeasurableMul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) :
    MeasurableMul H :=
  ⟨fun _ => (continuous_const.mul continuous_id).measurable,
    fun _ => (continuous_id.mul continuous_const).measurable⟩

section OrdinaryMatching

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {x : G}

private theorem ordinary_self_matching {μ : Measure G} {f f' : G → ℂ}
    (he : IsClosedEmbedding (twistedOrbitFunction (MonoidHom.id G) x id))
    (hc : IsClosed (twistedCentralizer (MonoidHom.id G) x : Set G))
    (hf : Continuous f) (hf₀ : HasCompactSupport f)
    (hf' : Continuous f') (hf'₀ : HasCompactSupport f')
    (h : ∀ (m : Measure (twistedCentralizer (MonoidHom.id G) x)) [m.IsHaarMeasure]
      [m.IsMulRightInvariant] (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) x))),
      IsCompatible (twistedCentralizer (MonoidHom.id G) x) μ m ν →
      twistedOrbitalIntegral (MonoidHom.id G) x ν f =
        twistedOrbitalIntegral (MonoidHom.id G) x ν f') :
    TwistedMatchingVia (MonoidHom.id G) (MonoidHom.id G) x x (ContinuousMulEquiv.refl _) μ μ f f' := by
  intro m _ _ m' _ ν ν' hν hν' hm
  change Measure.map id m = m' at hm
  rw [Measure.map_id] at hm
  subst m'
  have hνeq := hν.unique hc hν'
  subst ν'
  let := hν.regular
  exact ⟨integrable_twistedOrbitFunction_of_isClosedEmbedding _ _ he ν _ hf hf₀,
    integrable_twistedOrbitFunction_of_isClosedEmbedding _ _ he ν _ hf' hf'₀, h m ν hν⟩

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem twistedOrbitalIntegral_zero_fun {θ : G →* G} (x : G)
    (ν : Measure (LeftQuotient (twistedCentralizer θ x))) :
    twistedOrbitalIntegral θ x ν (fun _ => 0) = 0 := by
  have he : twistedOrbitFunction θ x (fun _ => (0 : ℂ)) = fun _ => 0 := by
    funext q
    induction q using Quotient.inductionOn
    rfl
  rw [twistedOrbitalIntegral, he, integral_zero]

end OrdinaryMatching

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)
  (P : D.base.SplitCoefficients)

namespace UnramifiedSimilitudeDatum

local instance : T2Space F := (LocalFieldData.ofInstances F).fieldT2
local instance (r : ℕ) : MeasurableSpace (GeneralLinear r F) := generalLinearBorel F r
local instance (r : ℕ) : BorelSpace (GeneralLinear r F) := generalLinear_borelSpace F r
local instance (r : ℕ) : LocallyCompactSpace (GeneralLinear r F) :=
  LocalFieldTopology.generalLinear_locallyCompactSpace F r
local instance (r : ℕ) : SecondCountableTopology (GeneralLinear r F) :=
  LocalFieldTopology.generalLinear_secondCountableTopology F r

private theorem isNormOf_of_isStablyConjugate {γ x : D.base.G} {δ : D.upper.G}
    (hx : D.base.IsStablyConjugate γ x) (hδ : D.IsNormOf x δ) :
    D.IsNormOf γ δ := by
  obtain ⟨a, ha⟩ := hx.2
  obtain ⟨b, hb⟩ := hδ.2
  refine ⟨hx.1.trans hδ.1, b * D.ambientExtend a, ?_⟩
  have h := congrArg D.ambientExtend ha
  rw [MulAut.conj_apply] at h hb ⊢
  simp only [map_mul, map_inv, ← D.baseChange_matrixUnit] at h
  rw [← hb, ← h]
  group

omit [NeZero n] in
private theorem baseFactor_cutoff_matching {r : ℕ} {a : GeneralLinear r F}
    (ha : IsRegularSemisimple a) (f : SchwartzBruhat (GeneralLinear r F))
    (hv : VanishesOffNorms D.generator D.degree (baseIntegralLinearHaar F r) f)
    [Decidable (IsNorm D.generator D.degree a)] :
    TwistedMatchingVia (MonoidHom.id _) (MonoidHom.id _) a a (ContinuousMulEquiv.refl _)
      (baseIntegralLinearHaar F r) (baseIntegralLinearHaar F r) f
      (if IsNorm D.generator D.degree a then (f : GeneralLinear r F → ℂ) else fun _ => 0) := by
  have he := isClosedEmbedding_glOrbit ha
  have hc := isClosed_twistedCentralizer (MonoidHom.id _) continuous_id a
  split
  · exact ordinary_self_matching he hc f.locallyConstant.continuous f.hasCompactSupport
      f.locallyConstant.continuous f.hasCompactSupport (by intros; rfl)
  · rename_i hn
    refine ordinary_self_matching he hc f.locallyConstant.continuous f.hasCompactSupport
      continuous_const HasCompactSupport.zero ?_
    intro m _ _ ν hν
    rw [twistedOrbitalIntegral_zero_fun]
    exact hv a ha hn m ν hν

set_option maxHeartbeats 800000 in
/-- The ordinary orbit function of a concordant tensor is integrable. Its orbital integral
vanishes at regular elements outside the similitude norm image. -/
theorem splitTensor_ordinary (t : SplitConcordantTensor D) {γ x : D.base.G}
    (hγ : D.base.IsRegularSemisimple γ) (hx : D.base.IsStablyConjugate γ x)
    (m : Measure (twistedCentralizer (MonoidHom.id D.base.G) x))
    [m.IsHaarMeasure] [m.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id D.base.G) x)))
    (hν : IsCompatible (twistedCentralizer (MonoidHom.id D.base.G) x) D.base.normalizedHaar m ν) :
    Integrable (twistedOrbitFunction (MonoidHom.id D.base.G) x (t.baseFunction P)) ν ∧
      (¬ (∃ δ, D.IsNormOf γ δ) →
        twistedOrbitalIntegral (MonoidHom.id D.base.G) x ν (t.baseFunction P) = 0) := by
  classical
  let T := LocalFieldData.ofInstances F
  let e := P.groupLinearEquiv
  let : SecondCountableTopology D.base.G := e.toHomeomorph.secondCountableTopology
  let (r : ℕ) : (baseIntegralLinearHaar F r).IsMulRightInvariant :=
    generalLinear_isMulRightInvariant F r _
  let idG := MonoidHom.id D.base.G
  let id₁ := MonoidHom.id (GeneralLinear n F)
  let id₂ := MonoidHom.id (GeneralLinear 1 F)
  let hθ : ∀ p, idG (e.symm p) = e.symm (id₁ p.1, id₂ p.2) := fun _ => rfl
  have hr := D.isRegularSemisimple_splitCoordinates P hγ hx
  let f₁ : GeneralLinear n F → ℂ :=
    if IsNorm D.generator D.degree (e x).1 then t.baseLinear else fun _ => 0
  let f₂ : GeneralLinear 1 F → ℂ :=
    if IsNorm D.generator D.degree (e x).2 then t.baseMultiplier else fun _ => 0
  have h₁ : TwistedMatchingVia id₁ id₁ (e x).1 (e x).1 (ContinuousMulEquiv.refl _)
      (baseIntegralLinearHaar F n) (baseIntegralLinearHaar F n) t.baseLinear f₁ :=
    D.baseFactor_cutoff_matching hr.1 t.baseLinear t.linearConcordant.1
  have h₂ : TwistedMatchingVia id₂ id₂ (e x).2 (e x).2 (ContinuousMulEquiv.refl _)
      (baseIntegralLinearHaar F 1) (baseIntegralLinearHaar F 1) t.baseMultiplier f₂ :=
    D.baseFactor_cutoff_matching hr.2 t.baseMultiplier t.multiplierConcordant.1
  have hc₁ (u v : glCentralizer (e x).1) : u * v = v * u :=
    Subtype.ext (commute_of_mem_glCentralizer_of_isRegularSemisimple hr.1 u.property v.property).eq
  have hc₂ (u v : glCentralizer (e x).2) : u * v = v * u :=
    Subtype.ext (commute_of_mem_glCentralizer_of_isRegularSemisimple hr.2 u.property v.property).eq
  let Ψ := productTwistedCentralizerEquiv e.symm e.symm id₁ id₂ idG id₁ id₂ idG hθ hθ x x
    (ContinuousMulEquiv.refl _) (ContinuousMulEquiv.refl _)
  have hΨ : Ψ = ContinuousMulEquiv.refl _ := by
    apply ContinuousMulEquiv.ext
    intro u
    apply Subtype.ext
    obtain ⟨_, _, he⟩ := productTwistedCentralizerEquiv_apply e.symm e.symm id₁ id₂ idG id₁ id₂ idG
      hθ hθ x x (ContinuousMulEquiv.refl _) (ContinuousMulEquiv.refl _) u
    change (Ψ u).val = u.val
    exact he.trans (e.symm_apply_apply _)
  have hm := TwistedMatchingVia.prod (D := e.symm) (D' := e.symm)
    (hθ := hθ) (hθ' := hθ) (δ := x) (δ' := x)
    continuous_id continuous_id continuous_id continuous_id continuous_id continuous_id h₁ h₂ hc₁ hc₂
  change TwistedMatchingVia idG idG x x Ψ _ _ (t.baseFunction P)
    (fun g => f₁ (e g).1 * f₂ (e g).2) at hm
  rw [hΨ, ← P.normalizedHaar_eq_prod_linear T.Integers (HasCompactPowers.iff_mem_integers T)
    T.isOpen_integers T.isCompact_integers] at hm
  obtain ⟨hi, -, he⟩ := hm m m ν ν hν hν Measure.map_id
  refine ⟨hi, fun hnn => ?_⟩
  have hzero : (fun g => f₁ (e g).1 * f₂ (e g).2) = fun _ => 0 := by
    funext g
    by_cases hN : IsNorm D.generator D.degree (e x).1
    · have hN' : ¬ IsNorm D.generator D.degree (e x).2 := by
        intro hN'
        obtain ⟨δ, hδ⟩ := (D.exists_isNormOf_iff_linear P x).mpr ⟨hN, hN'⟩
        exact hnn ⟨δ, D.isNormOf_of_isStablyConjugate hx hδ⟩
      simp [f₂, hN']
    · simp [f₁, hN]
  rw [hzero, twistedOrbitalIntegral_zero_fun] at he
  exact he

end UnramifiedSimilitudeDatum

/-- A pair of similitude functions is the same finite sum of paired tensors in the split
charts. Each tensor has general linear concordance in the two factors. -/
def IsSplitTensorExpansion (f : D.base.G → ℂ) (φ : D.upper.G → ℂ) : Prop :=
  ∃ (m : ℕ) (t : Fin m → SplitConcordantTensor D),
    (∀ g, f g = ∑ i, (t i).baseFunction P g) ∧ (∀ g, φ g = ∑ i, (t i).upperFunction P g)

private theorem one_signedOrbitalIntegral {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {θ : G →* G} {X : Set G} (r : ConjugacyRepresentatives θ X)
    {μ : Measure G} (o : RegularOrbitalMeasures θ μ X) (f : G → ℂ)
    [Subsingleton (Fin r.count)] (i : Fin r.count) :
    r.signedOrbitalIntegral o (fun _ => 1) f =
      twistedOrbitalIntegral θ (r.rep i : G) (o.quotient (r.rep i)) f := by
  classical
  unfold ConjugacyRepresentatives.signedOrbitalIntegral
  simp only [one_mul]
  exact Finset.sum_eq_single i (fun j _ h => (h (Subsingleton.elim j i)).elim)
    (fun h => (h (Finset.mem_univ _)).elim)

namespace UnramifiedSimilitudeDatum

set_option maxHeartbeats 900000 in
/-- A finite sum of factor-concordant tensors has the regular stable matching identity. -/
theorem regularStableMatching_of_splitTensorExpansion {f : SchwartzBruhat D.base.G}
    {φ : SchwartzBruhat D.upper.G} (h : IsSplitTensorExpansion D P f φ) :
    RegularStableMatching D f φ := by
  classical
  obtain ⟨m, t, hf, hφ⟩ := h
  intro γ hγ
  refine ⟨⟨P.stableClassRepresentatives γ⟩, ⟨D.normFibreRepresentatives P γ⟩, ?_⟩
  intro rF rL μ hμ hF hL
  let := hμ
  refine ⟨D.exists_splitOrbitalMeasures P hγ μ hF hL, ?_⟩
  intro oF oL ho
  let idG := MonoidHom.id D.base.G
  let σ := D.action.toMonoidHom
  let X := {x : D.base.G | D.base.IsStablyConjugate γ x}
  let Y := {δ : D.upper.G | D.IsNormOf γ δ}
  have ordinary (x : X) (j : Fin m) :=
    let := oF.haar x
    let := oF.rightInvariant x
    D.splitTensor_ordinary P (t j) hγ x.property (oF.centralizer x) (oF.quotient x) (oF.compatible x)
  have matching (x : X) (δ : Y) (j : Fin m) :
      Integrable (twistedOrbitFunction idG x.val ((t j).baseFunction P)) (oF.quotient x) ∧
      Integrable (twistedOrbitFunction σ δ.val ((t j).upperFunction P)) (oL.quotient δ) ∧
      twistedOrbitalIntegral idG x.val (oF.quotient x) ((t j).baseFunction P) =
        twistedOrbitalIntegral σ δ.val (oL.quotient δ) ((t j).upperFunction P) := by
    let eF := (D.base.centralizerConj hγ (hF x).val (hF x).property x.property.1).trans
      (centralizerIdEquiv D.base x.val)
    let eL : D.base.centralizer γ ≃ₜ* twistedCentralizer σ δ.val :=
      D.twistedCentralizerConj hγ (hL δ).val (hL δ).property δ.property.1
    let e := eF.symm.trans eL
    have hmF : oF.centralizer x = Measure.map eF μ := ho.1 x
    have hmL : oL.centralizer δ = Measure.map eL μ := ho.2 δ
    have hm : Measure.map e (oF.centralizer x) = oL.centralizer δ := by
      have he : Measurable (e : _ → _) := e.continuous.measurable
      have heF : Measurable (eF : _ → _) := eF.continuous.measurable
      rw [hmF, hmL, Measure.map_map he heF]
      congr 1
      funext a
      change eL (eF.symm (eF a)) = eL a
      rw [eF.symm_apply_apply]
    let := oF.haar x
    let := oF.rightInvariant x
    let := oL.rightInvariant δ
    exact D.splitTensor_twistedMatchingVia P (t j) hγ x.property δ.property (hF x).val
      (hF x).property (hL δ).val (hL δ).property (oF.centralizer x) (oL.centralizer δ)
      (oF.quotient x) (oL.quotient δ) (oF.compatible x) (oL.compatible δ) hm
  have hFsum (x : X) : twistedOrbitFunction idG x.val (f : D.base.G → ℂ) =
      fun q => ∑ i, twistedOrbitFunction idG x.val ((t i).baseFunction P) q := by
    rw [funext hf, Langlands.TraceFormula.twistedOrbitFunction_finsetSum]
  have hLsum (δ : Y) : twistedOrbitFunction σ δ.val (φ : D.upper.G → ℂ) =
      fun q => ∑ i, twistedOrbitFunction σ δ.val ((t i).upperFunction P) q := by
    rw [funext hφ, Langlands.TraceFormula.twistedOrbitFunction_finsetSum]
  let : Subsingleton (Fin rF.count) :=
    ⟨fun i j => rF.distinct i j (P.isTwistedConjugate_of_isStablyConjugate
      (rF.rep i).property (rF.rep j).property)⟩
  let : Subsingleton (Fin rL.count) :=
    ⟨fun i j => rL.distinct i j (D.isTwistedConjugate_of_isNormOf P
      (rL.rep i).property (rL.rep j).property)⟩
  have hγ' : D.base.IsStablyConjugate γ γ :=
    (P.isStablyConjugate_iff_conj γ γ).mpr ⟨1, by simp⟩
  obtain ⟨i₀, _⟩ := rF.covers ⟨γ, hγ'⟩
  let x := rF.rep i₀
  refine ⟨fun i => ?_, fun j => ?_, ?_⟩
  · rw [hFsum]
    exact integrable_finsetSum _ (fun j _ => (ordinary (rF.rep i) j).1)
  · rw [hLsum]
    exact integrable_finsetSum _ (fun k _ => (matching x (rL.rep j) k).2.1)
  · rw [one_signedOrbitalIntegral rF oF _ i₀]
    by_cases hY : Nonempty Y
    · obtain ⟨j₀, _⟩ := rL.covers hY.some
      let δ := rL.rep j₀
      rw [one_signedOrbitalIntegral rL oL _ j₀]
      change twistedOrbitalIntegral idG x.val (oF.quotient x) _ =
        twistedOrbitalIntegral σ δ.val (oL.quotient δ) _
      unfold twistedOrbitalIntegral
      rw [hFsum x, hLsum δ, integral_finsetSum _ (fun j _ => (ordinary x j).1),
        integral_finsetSum _ (fun j _ => (matching x δ j).2.1)]
      exact Finset.sum_congr rfl fun j _ => (matching x δ j).2.2
    · have hn : ¬ ∃ δ, D.IsNormOf γ δ := fun ⟨δ, hδ⟩ => hY ⟨⟨δ, hδ⟩⟩
      let : IsEmpty (Fin rL.count) := ⟨fun j => hY ⟨rL.rep j⟩⟩
      rw [show rL.signedOrbitalIntegral oL (fun _ => 1) φ = 0 from Finset.sum_of_isEmpty _]
      change twistedOrbitalIntegral idG x.val (oF.quotient x) _ = 0
      unfold twistedOrbitalIntegral
      rw [hFsum x, integral_finsetSum _ (fun j _ => (ordinary x j).1)]
      exact Finset.sum_eq_zero fun j _ => (ordinary x j).2 hn

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
