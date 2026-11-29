import Langlands.BaseChange.CyclicAlgebraDeterminant
import Langlands.BaseChange.SigmaDiscreteEllipticNonvanishingReduction
import Langlands.BaseChange.SigmaLiftNormTwist
import Langlands.BaseChange.TwistedCharacter.TwistRegularity
import Langlands.Representation.Whittaker.MirabolicPairingRigidityElementary

/-! # Trace comparison for determinant characters acting by scalars -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory Langlands.HarmonicAnalysis

universe uF uE uV uW

/-- An irreducible scalar action has a one-dimensional carrier. -/
theorem finrank_eq_one_of_scalarAction {G V : Type*} [Monoid G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (hρ : ρ.IsIrreducible) (χ : G → ℂ)
    (haction : ∀ g, ρ g = χ g • LinearMap.id) : Module.finrank ℂ V = 1 := by
  obtain ⟨v, hv⟩ := Langlands.Whittaker.MirabolicRigidity.exists_ne_zero_of_isIrreducible ρ hρ
  let S : Subrepresentation ρ :=
    { toSubmodule := ℂ ∙ v
      apply_mem_toSubmodule := fun g x hx => by
        rw [haction g, LinearMap.smul_apply, LinearMap.id_apply]
        exact (ℂ ∙ v).smul_mem _ hx }
  have hS : S = ⊤ := by
    refine (hρ.eq_bot_or_eq_top S).resolve_left fun h => hv ?_
    have hmem : v ∈ S.toSubmodule := Submodule.mem_span_singleton_self v
    rw [h] at hmem
    exact (Submodule.mem_bot ℂ).mp hmem
  have hspan : (ℂ ∙ v) = ⊤ := congrArg Subrepresentation.toSubmodule hS
  rw [← finrank_top, ← hspan]
  exact finrank_span_singleton hv

/-- The trace distribution of an irreducible scalar action integrates the
scalar against the test. -/
theorem distribution_of_scalarAction {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [AddCommGroup V] [Module ℂ V] (μ : Measure G) [μ.IsHaarMeasure]
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ) (hi : ρ.IsIrreducible)
    (χ : G → ℂ) (haction : ∀ g, ρ g = χ g • LinearMap.id) (f : SchwartzBruhat G) :
    Character.distribution μ ρ hρ f = ∫ g, f g * χ g ∂μ := by
  have hdim := finrank_eq_one_of_scalarAction ρ hi χ haction
  let : FiniteDimensional ℂ V := FiniteDimensional.of_finrank_pos (hdim.symm ▸ Nat.one_pos)
  let b := Module.finBasis ℂ V
  have hact : Hecke.integratedAction μ ρ hρ.1 f = (∫ g, f g * χ g ∂μ) • LinearMap.id := by
    ext v
    refine b.ext_elem fun i => ?_
    rw [← b.coord_apply, ← b.coord_apply, Hecke.integratedAction_dual, LinearMap.smul_apply,
      LinearMap.id_apply, map_smul, smul_eq_mul, ← integral_mul_const]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun g => ?_
    change f g * b.coord i (ρ g v) = f g * χ g * b.coord i v
    rw [haction g, LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_eq_mul, mul_assoc]
  rw [Character.distribution_apply, FiniteRankEnd.trace_eq_ambient]
  change LinearMap.trace ℂ V (Hecke.integratedAction μ ρ hρ.1 f) = _
  rw [hact, map_smul, LinearMap.trace_id, hdim, Nat.cast_one, smul_eq_mul, mul_one]

/-- Compatible scalar determinant characters give a twisted and ordinary trace
identity on concordant test pairs. -/
def DeterminantScalarTraceComparisonStatement : Prop :=
  ∀ (F : Type uF) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (E : Type uE) [CommRing E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
    [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (l n : ℕ), (hcyc : IsCyclicAlgebra σ l) →
    haveI : Module.Finite F E := hcyc.1
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    haveI := generalLinear_t2Space_of_finite F E n
    haveI := generalLinear_locallyCompactSpace_of_finite F E n
    haveI := generalLinear_totallyDisconnectedSpace_of_finite F E n
    ∀ (V : Type uV) [AddCommGroup V] [Module ℂ V] (W : Type uW) [AddCommGroup W] [Module ℂ W]
      (π : Representation ℂ (GeneralLinear n F) V) (τ : Representation ℂ (GeneralLinear n E) W)
      (hπ : IsAdmissible π) (hτ : IsAdmissible τ), π.IsIrreducible → τ.IsIrreducible →
      ∀ ω : Fˣ →* ℂˣ,
        let χF := ω.comp (GeneralLinear.determinant (n := n))
        let χE := (ω.comp (Units.map (Algebra.norm F : E →* F))).comp
          (GeneralLinear.determinant (n := n))
        IsOpen (χF.ker : Set (GeneralLinear n F)) → IsOpen (χE.ker : Set (GeneralLinear n E)) →
        (∀ g, π g = (χF g : ℂ) • LinearMap.id) → (∀ δ, τ δ = (χE δ : ℂ) • LinearMap.id) →
        ∃ A : SigmaIntertwiner σ n τ,
          ∀ [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
            [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]
            (μF : Measure (GeneralLinear n F)) [μF.IsHaarMeasure]
            (μE : Measure (GeneralLinear n E)) [μE.IsHaarMeasure]
            (φ : SchwartzBruhat (GeneralLinear n E)) (f : SchwartzBruhat (GeneralLinear n F)),
            AreConcordant σ l μF μE φ f →
            twistedDistribution μE τ hτ A.toLinearMap φ = Character.distribution μF π hπ f

/-- Weight the test functions by the two characters, and apply the integral
comparison for their matching orbital integrals. -/
theorem determinantScalarTraceComparison : DeterminantScalarTraceComparisonStatement.{uF, uE, uV, uW} := by
  intro F _ _ _ _ E _ _ _ _ _ σ l n hcyc V _ _ W _ _ π τ hπ hτ hiπ hiτ ω χF χE hF hE hπχ hτχ
  have : Module.Finite F E := hcyc.1
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  have := generalLinear_t2Space_of_finite F E n
  have := generalLinear_locallyCompactSpace_of_finite F E n
  have := generalLinear_totallyDisconnectedSpace_of_finite F E n
  have hstable (g : GeneralLinear n E) : χE (entrywiseAut σ n g) = χE g := by
    apply congrArg ω
    change Units.map (Algebra.norm F : E →* F)
      (GeneralLinear.determinant (Matrix.GeneralLinearGroup.map σ.toRingHom g)) = _
    rw [Matrix.GeneralLinearGroup.map_det]
    exact Units.ext (Algebra.norm_eq_of_algEquiv σ (GeneralLinear.determinant g : E))
  let A : SigmaIntertwiner σ n τ := Representation.Equiv.mk (LinearEquiv.refl ℂ W) (fun g => by
    change LinearMap.id.comp (τ g) = (τ (entrywiseAut σ n g)).comp LinearMap.id
    rw [LinearMap.id_comp, LinearMap.comp_id, hτχ, hτχ, hstable])
  refine ⟨A, ?_⟩
  intro _ _ _ _ μF _ μE _ φ f hcon
  have hval {δ : GeneralLinear n E} {γ : GeneralLinear n F}
      (h : IsNormAssociated σ l δ γ) : χE δ = χF γ :=
    congrArg ω (h.norm_determinant_units_eq hcyc)
  let φ' := characterMultiplyTest χE hE φ
  let f' := characterMultiplyTest χF hF f
  have hcon' : AreConcordant σ l μF μE φ' f' := hcon.mul_characters χF χE hstable (fun _ _ => hval)
  have hint := concordantIntegrableIntegralEquality F E σ l n hcyc μF μE φ' f'
    (Distribution.test_integrable μE φ') (Distribution.test_integrable μF f') hcon'
  rw [show A.toLinearMap = (1 : Module.End ℂ W) from rfl, twistedDistribution_one,
    distribution_of_scalarAction μE τ hτ hiτ _ hτχ,
    distribution_of_scalarAction μF π hπ hiπ _ hπχ]
  simpa only [φ', f', characterMultiplyTest_apply, mul_comm] using hint

end Langlands.BaseChange
