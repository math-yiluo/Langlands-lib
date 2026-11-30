import Langlands.BaseChange.CyclicAlgebraDeterminant
import Langlands.BaseChange.SigmaDiscreteEllipticNonvanishingReduction
import Langlands.BaseChange.SigmaLiftNormTwist
import Langlands.HarmonicAnalysis.SchwartzBruhatProduct
import Langlands.Representation.Character.WeightedTest

/-! # Concordant traces for one-dimensional norm pullbacks -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear HarmonicAnalysis MeasureTheory

section CharacterIntegral

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A one-dimensional smooth action by a character gives its integral against the test. -/
private theorem distribution_eq_integral_of_scalar
    (μ : Measure G) [μ.IsHaarMeasure] {ρ : Representation ℂ G V} (hρ : IsAdmissible ρ)
    (hdim : Module.finrank ℂ V = 1) (χ : G →* ℂˣ)
    (hscalar : ∀ g x, ρ g x = (χ g : ℂ) • x) (f : SchwartzBruhat G) :
    Character.distribution μ ρ hρ f = ∫ g, (χ g : ℂ) * f g ∂μ := by
  let : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by simp [hdim])
  let e : V ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq _ _ (hdim.trans (Module.finrank_self ℂ).symm)
  have hact : Hecke.integratedAction μ ρ hρ.1 f =
      (∫ g, (χ g : ℂ) * f g ∂μ) • LinearMap.id := by
    ext x
    apply e.injective
    change e.toLinearMap (Hecke.integratedAction μ ρ hρ.1 f x) =
      e ((∫ g, (χ g : ℂ) * f g ∂μ) • x)
    rw [Hecke.integratedAction_dual, map_smul, smul_eq_mul, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    change f g * e (ρ g x) = (χ g : ℂ) * f g * e x
    rw [hscalar, map_smul, smul_eq_mul]
    ring
  rw [Character.distribution_apply, FiniteRankEnd.trace_eq_ambient]
  change LinearMap.trace ℂ V (Hecke.integratedAction μ ρ hρ.1 f) = _
  rw [hact, map_smul, LinearMap.trace_id, hdim, Nat.cast_one, smul_eq_mul, mul_one]

omit [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] in
/-- The scalar character of a smooth action is locally constant, as seen on a nonzero vector. -/
private theorem isLocallyConstant_of_scalar {ρ : Representation ℂ G V}
    (hρ : IsAdmissible ρ) (hdim : Module.finrank ℂ V = 1) (χ : G →* ℂˣ)
    (hscalar : ∀ g x, ρ g x = (χ g : ℂ) • x) :
    IsLocallyConstant fun g => (χ g : ℂ) := by
  let : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by simp [hdim])
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  apply IsLocallyConstant.iff_isOpen_fiber.mpr
  intro c
  change IsOpen {g | (χ g : ℂ) = c}
  have hfiber : {g | (χ g : ℂ) = c} = {g | ρ g x = c • x} := by
    ext g
    simp only [Set.mem_ofPred_eq, hscalar]
    exact (smul_left_injective ℂ hx).eq_iff.symm
  rw [hfiber]
  exact (Hecke.orbitMap_locallyConstant ρ (hρ.1 x)).isOpen_fiber _

end CharacterIntegral

universe u v uV uW

set_option maxHeartbeats 700000 in
/-- One-dimensional representations with scalar characters related by the algebra norm
satisfy the distributional lift identity for the identity intertwiner and constant one. -/
theorem isSigmaLift_normComp_of_scalar
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (E : Type v) [CommRing E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
    [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (l n : ℕ) (hcyc : IsCyclicAlgebra σ l) :
    haveI : Module.Finite F E := hcyc.1
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    haveI := generalLinear_t2Space_of_finite F E n
    haveI := generalLinear_locallyCompactSpace_of_finite F E n
    haveI := generalLinear_totallyDisconnectedSpace_of_finite F E n
    ∀ {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]
      (π : Representation ℂ (GeneralLinear n F) V) (hπ : IsAdmissible π)
      (τ : Representation ℂ (GeneralLinear n E) W) (hτ : IsAdmissible τ)
      (χ : Fˣ →* ℂˣ),
      Module.finrank ℂ V = 1 → Module.finrank ℂ W = 1 →
      (∀ g x, π g x = (χ (determinant g) : ℂ) • x) →
      (∀ g x, τ g x = (χ (Units.map (Algebra.norm F : E →* F) (determinant g)) : ℂ) • x) →
      ∃ A : SigmaIntertwiner σ n τ, A.toLinearMap = LinearMap.id ∧
        IsSigmaLift σ l π hπ τ hτ A 1 := by
  let : Module.Finite F E := hcyc.1
  let := LocalFieldTopology.generalLinear_t2Space F n
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  let := generalLinear_t2Space_of_finite F E n
  let := generalLinear_locallyCompactSpace_of_finite F E n
  let := generalLinear_totallyDisconnectedSpace_of_finite F E n
  intro V _ _ W _ _ π hπ τ hτ χ hdimF hdimE hπscalar hτscalar
  let χF := χ.comp (determinant (n := n))
  let χE := (χ.comp (Units.map (Algebra.norm F : E →* F))).comp (determinant (n := n))
  have hσ (g : GeneralLinear n E) : χE (entrywiseAut σ n g) = χE g := by
    change χ (Units.map (Algebra.norm F : E →* F)
        (determinant (Matrix.GeneralLinearGroup.map σ.toRingHom g))) = χE g
    rw [Matrix.GeneralLinearGroup.map_det]
    apply congrArg χ
    exact Units.ext (Algebra.norm_eq_of_algEquiv σ (determinant g : E))
  let A : SigmaIntertwiner σ n τ := Representation.Equiv.mk (LinearEquiv.refl ℂ W) fun g => by
    ext x
    change τ g x = τ (entrywiseAut σ n g) x
    rw [hτscalar, hτscalar]
    exact congrArg (fun z : ℂˣ => (z : ℂ) • x) (hσ g).symm
  refine ⟨A, rfl, one_ne_zero, ?_⟩
  let : MeasurableSpace (GeneralLinear n F) := borel _
  have : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear n E) := borel _
  have : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
  intro μF _ μE _ φ f h
  change twistedDistribution μE τ hτ 1 φ = 1 * Character.distribution μF π hπ f
  rw [twistedDistribution_one, one_mul,
    distribution_eq_integral_of_scalar μE hτ hdimE χE hτscalar,
    distribution_eq_integral_of_scalar μF hπ hdimF χF hπscalar]
  have hlocF := isLocallyConstant_of_scalar hπ hdimF χF hπscalar
  have hlocE := isLocallyConstant_of_scalar hτ hdimE χE hτscalar
  exact concordantIntegrableIntegralEquality F E σ l n hcyc μF μE _ _
    (SchwartzBruhat.integrable (Character.weightedTest χE hlocE φ) μE)
    (SchwartzBruhat.integrable (Character.weightedTest χF hlocF f) μF)
    (h.mul_characters χF χE hσ fun _ _ ha => congrArg χ (ha.norm_determinant_units_eq hcyc))

end Langlands.BaseChange
