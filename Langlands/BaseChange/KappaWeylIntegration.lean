import Langlands.BaseChange.CharacterFunction
import Langlands.BaseChange.CyclicInductionInducedIntertwiner
import Langlands.BaseChange.KappaCharacterCovariance
import Langlands.BaseChange.LeviClassSystem
import Langlands.BaseChange.WeylIntegrationFormula

/-! # The Weyl formula for a determinant-twisted trace -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear HarmonicAnalysis JacquetLanglands MeasureTheory QuotientIntegration TraceFormula
  _root_.Topology

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
  LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

universe u uV

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]

open Classical in
/-- The torus integrand for a determinant-twisted trace, extended by zero
at singular points. -/
def WeylTorus.kappaCharacterIntegrand (T : WeylTorus F n)
    (ν : ∀ γ : T.regularPoints, Measure (LeftQuotient (glCentralizer γ.val.val)))
    (κ : Fˣ →* Circle) (Θ f : GeneralLinear n F → ℂ) (γ : T.val) : ℂ :=
  if h : γ ∈ T.regularPoints then
    (T.integrationWeight γ : ℂ) * (Θ γ.val * kappaOrbitalIntegral κ γ.val (ν ⟨γ, h⟩) f)
  else 0

variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (GeneralLinear n F) V} {hρ : IsAdmissible ρ}
  {A : Module.End ℂ V} {κ : Fˣ →* Circle} {Θ : GeneralLinear n F → ℂ}

omit [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)] in
private theorem orbitalIntegral_mul_character
    (hA : IsKappaIntertwiner κ ρ A)
    (hΘ : ∀ g, IsRegularSemisimple g → HasTwistedCharacterValue ρ hρ A g (Θ g))
    {g : GeneralLinear n F} (hg : IsRegularSemisimple g)
    (ν : Measure (LeftQuotient (glCentralizer g))) (f : GeneralLinear n F → ℂ) :
    orbitalIntegral g ν (fun x => f x * Θ x) = Θ g * kappaOrbitalIntegral κ g ν f := by
  classical
  let χ := kappaDeterminantCharacter κ n
  have hcov (x : GeneralLinear n F) :
      Θ (x⁻¹ * g * x) = (χ x : ℂ) * Θ g := by
    have h := (hΘ g hg).kappaConj (χ := χ) (hA.2 x⁻¹)
    simp only [map_inv, inv_inv] at h
    exact (hΘ _ (isRegularSemisimple_conj hg x)).unique h
  by_cases hω : ∀ x ∈ glCentralizer g, (κ.comp determinant) x = 1
  · rw [kappaOrbitalIntegral, dite_eq_left hω, weightedOrbitalIntegral, ← integral_const_mul]
    unfold orbitalIntegral twistedOrbitalIntegral
    congr 1
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      simp only [twistedOrbitFunction_mk, MonoidHom.id_apply, weightedOrbitFunction_mk, hcov]
      change f (x⁻¹ * g * x) * ((χ x : ℂ) * Θ g) =
        Θ g * ((χ x : ℂ) * f (x⁻¹ * g * x))
      ac_rfl
  · have hg0 : Θ g = 0 := by
      push Not at hω
      obtain ⟨x, hx, hxω⟩ := hω
      have hxg : Commute x g := by
        rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at hx
        exact hx
      have hxχ : x ∉ χ.ker := by
        intro hx1
        apply hxω
        apply Subtype.ext
        exact congrArg (fun z : ℂˣ => (z : ℂ)) (MonoidHom.mem_ker.mp hx1)
      exact (hΘ g hg).eq_zero_of_commute_not_mem_ker (hA.2 x) hxg hxχ
    rw [hg0, zero_mul]
    unfold orbitalIntegral twistedOrbitalIntegral
    have heq : twistedOrbitFunction (MonoidHom.id (GeneralLinear n F)) g (fun x => f x * Θ x) =
        fun _ => 0 := by
      funext q
      induction q using Quotient.inductionOn with
      | h x => simp only [twistedOrbitFunction_mk, MonoidHom.id_apply, hcov, hg0, mul_zero]
    rw [heq, integral_zero]

/-- A locally integrable determinant-twisted character, locally constant
at regular points, gives a Weyl expansion against the determinant-weighted
orbital integrals. The measures can be chosen independently of the test
function. -/
def KappaWeylIntegrationStatement (ρ : Representation ℂ (GeneralLinear n F) V)
    (κ : Fˣ →* Circle) : Prop :=
  ∀ (hρ : IsAdmissible ρ) (A : Module.End ℂ V), IsKappaIntertwiner κ ρ A →
    ∀ Θ : GeneralLinear n F → ℂ, IsTwistedCharacterFunction ρ hρ A Θ →
      (∀ g, IsRegularSemisimple g → ∀ᶠ x in 𝓝 g, Θ x = Θ g) →
      ∀ (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure]
        (S : Set (WeylTorus F n)), WeylTorus.IsRepresentativeSet S →
        ∀ (μT : ∀ T : S, Measure T.val.val), (∀ T : S, (μT T).IsHaarMeasure) →
          (∀ T : S, Finite T.val.RationalWeylGroup) ∧
          ∃ (μC : ∀ (T : S) (γ : T.val.regularPoints), Measure (glCentralizer γ.val.val))
            (ν : ∀ (T : S) (γ : T.val.regularPoints),
              Measure (LeftQuotient (glCentralizer γ.val.val))),
            (∀ (T : S) (γ : T.val.regularPoints),
              ∃ (_ : (μC T γ).IsHaarMeasure) (_ : (μC T γ).IsMulRightInvariant),
                Measure.map Subtype.val (μC T γ) = Measure.map Subtype.val (μT T) ∧
                IsCompatible (glCentralizer γ.val.val) μ (μC T γ) (ν T γ)) ∧
            ∀ f : SchwartzBruhat (GeneralLinear n F),
              let I (T : S) := T.val.kappaCharacterIntegrand (ν T) κ Θ f
              (∀ T : S, Integrable (I T) (μT T)) ∧
              Summable (fun T : S => ∫ γ, ‖I T γ‖ ∂μT T) ∧
              twistedDistribution μ ρ hρ A f = ∑' T : S, ∫ γ, I T γ ∂μT T

theorem kappaWeylIntegration : KappaWeylIntegrationStatement ρ κ := by
  intro hρ A hA Θ hΘ hloc μ _ S hS μT hμT
  classical
  borelize (GeneralLinear n F)
  obtain ⟨hFin, μC, ν, hC, hW⟩ := weylIntegrationFormula F n μ S hS μT hμT
  refine ⟨hFin, μC, ν, hC, ?_⟩
  intro f I
  have hInt : Integrable (fun x => f x * Θ x) μ :=
    (hΘ μ).1.integrable_smul_left_of_hasCompactSupport f.continuous f.hasCompactSupport
  obtain ⟨_, hIntT, hsum, hEq⟩ := hW _ hInt
  have hI (T : S) : (fun γ =>
      if h : γ ∈ T.val.regularPoints then
        (T.val.integrationWeight γ : ℂ) * orbitalIntegral γ.val (ν T ⟨γ, h⟩) (fun x => f x * Θ x)
      else 0) = I T := by
    funext γ
    by_cases h : γ ∈ T.val.regularPoints
    · simp only [I, WeylTorus.kappaCharacterIntegrand, dite_eq_left h]
      rw [orbitalIntegral_mul_character hA (fun g hg => hΘ.hasTwistedCharacterValue (hloc g hg))
        h (ν T ⟨γ, h⟩)]
    · simp only [I, WeylTorus.kappaCharacterIntegrand, dite_eq_right h]
  refine ⟨fun T => hI T ▸ hIntT T, hsum.congr ?_, ?_⟩
  · intro T
    rw [← hI T]
  · rw [(hΘ μ).2 f, hEq]
    exact tsum_congr fun T => by rw [hI T]

end Langlands.BaseChange
