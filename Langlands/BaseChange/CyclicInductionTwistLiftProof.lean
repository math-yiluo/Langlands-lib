import Langlands.BaseChange.CyclicInductionTwistLiftStatement
import Langlands.BaseChange.CyclicInductionCentralizer
import Langlands.BaseChange.TwistedLocalDescent.DiscriminantWeight
import Langlands.JacquetLanglands.EssentiallySquareIntegrable
import Langlands.Representation.Twist.ContinuousCharacterProof
import Langlands.Representation.Twist.RealPower
import Langlands.Topology.LocallyProfiniteProof

/-!
# `κ`-lifts and twists by characters

A proof of `CyclicInductionTwistLiftStatement` (Henniart–Herb, Proposition 4.5 (b)): multiplying
a pair of matching test functions by `χ ∘ det` on `GL_{md}(F)` and by `χ ∘ N_{E/F} ∘ det` on
`GL_m(E)` keeps them matching, and turns the traces of the twisted representations into the
traces of the original ones. The module also proves the case of the real powers `ν^s` of the
normalized absolute values. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands
open Langlands.QuotientIntegration Langlands.TraceFormula

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v uV uW uG

section Helpers

/-- The field norm of a finite extension is continuous for the module topology. -/
theorem continuous_algebraNorm_of_moduleTopology {F : Type u} [Field F]
    [TopologicalSpace F] [IsTopologicalRing F] {E : Type v} [CommRing E] [Algebra F E]
    [Module.Finite F E] [TopologicalSpace E] [IsModuleTopology F E] :
    Continuous (Algebra.norm F : E → F) := by
  let b := Module.finBasis F E
  change Continuous (fun x : E => Algebra.norm F x)
  simp_rw [Algebra.norm_eq_matrix_det b]
  exact (IsModuleTopology.continuous_of_linearMap
    (Algebra.leftMulMatrix b).toLinearMap).matrix_det

/-- A continuous complex character of the units of a nonarchimedean local field is locally
constant. -/
theorem isLocallyConstant_units_character {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (χ : Fˣ →* ℂˣ)
    (hχ : Continuous (fun z : Fˣ => (χ z : ℂ))) :
    IsLocallyConstant (fun z : Fˣ => (χ z : ℂ)) := by
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.units_locallyCompactSpace F
  have := LocalFieldTopology.units_totallyDisconnectedSpace F
  have : NonarchimedeanGroup Fˣ := by
    refine ⟨fun U hU => ?_⟩
    obtain ⟨H, _, hH⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig _).mp
      Langlands.Topology.isLocallyProfinite_of_mathlib).2 U hU
    exact ⟨H, hH⟩
  exact RankinSelberg.isLocallyConstant_of_continuous_complex_character χ
    (Units.isEmbedding_val₀.continuous_iff.mpr hχ)

/-- The product of a Schwartz–Bruhat function with a locally constant function. -/
def schwartzBruhatWeight {G : Type uG} [TopologicalSpace G] (χ : G → ℂ)
    (hχ : IsLocallyConstant χ) (f : SchwartzBruhat G) : SchwartzBruhat G :=
  ⟨fun g => f g * χ g, f.locallyConstant.comp₂ hχ (· * ·), f.hasCompactSupport.mul_right⟩

@[simp]
theorem schwartzBruhatWeight_apply {G : Type uG} [TopologicalSpace G] (χ : G → ℂ)
    (hχ : IsLocallyConstant χ) (f : SchwartzBruhat G) (g : G) :
    schwartzBruhatWeight χ hχ f g = f g * χ g :=
  rfl

/-- The twisted trace of a character twist is the twisted trace of the original representation
against the weighted test function. -/
theorem twistedDistribution_twist_eq_weight {G : Type uG} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    (χ : G →* ℂˣ) (hχ : IsLocallyConstant (fun g => (χ g : ℂ)))
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ) (hρ' : IsAdmissible (twist χ ρ))
    (A : Module.End ℂ V) (f : SchwartzBruhat G) :
    twistedDistribution μ (twist χ ρ) hρ' A f =
      twistedDistribution μ ρ hρ A (schwartzBruhatWeight (fun g => (χ g : ℂ)) hχ f) := by
  let f' := schwartzBruhatWeight (fun g => (χ g : ℂ)) hχ f
  have ha : Hecke.integratedAction μ (twist χ ρ) hρ'.1 f =
      Hecke.integratedAction μ ρ hρ.1 f' := by
    apply LinearMap.ext
    intro z
    rw [Hecke.integratedAction_apply, Hecke.integratedAction_apply]
    congr 1
    apply SimpleFunc.ext
    intro g
    simp only [Hecke.actionIntegrand_apply]
    change f g • ((χ g : ℂ) • ρ g z) = (f g * (χ g : ℂ)) • ρ g z
    rw [smul_smul]
  rw [twistedDistribution_apply, twistedDistribution_apply]
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  change (Character.finiteRankIntegratedAction μ (twist χ ρ) hρ' f).val.comp A =
    (Character.finiteRankIntegratedAction μ ρ hρ f').val.comp A
  rw [Character.finiteRankIntegratedAction_coe, Character.finiteRankIntegratedAction_coe, ha]

/-- The character of a character twist is the character of the original representation
against the weighted test function. -/
theorem distribution_twist_eq_weight {G : Type uG} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    (χ : G →* ℂˣ) (hχ : IsLocallyConstant (fun g => (χ g : ℂ)))
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ) (hρ' : IsAdmissible (twist χ ρ))
    (f : SchwartzBruhat G) :
    Character.distribution μ (twist χ ρ) hρ' f =
      Character.distribution μ ρ hρ (schwartzBruhatWeight (fun g => (χ g : ℂ)) hχ f) := by
  rw [← twistedDistribution_one μ (twist χ ρ) hρ',
    twistedDistribution_twist_eq_weight μ χ hχ ρ hρ hρ', twistedDistribution_one]

/-- Multiplying the test function by a character of `G` that is constant on the conjugacy class
of `δ` multiplies the weighted orbital integral at `δ` by its value at `δ`. -/
theorem weightedOrbitalIntegral_mul_classFunction {G : Type uG} [Group G] (ω : G →* Circle)
    (δ : G) (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id G) δ, ω c = 1)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))) (f : G → ℂ)
    (χ : G →* ℂˣ) :
    weightedOrbitalIntegral ω δ hω ν (fun g => f g * (χ g : ℂ)) =
      (χ δ : ℂ) * weightedOrbitalIntegral ω δ hω ν f := by
  unfold weightedOrbitalIntegral
  rw [← integral_const_mul]
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h x =>
    rw [weightedOrbitFunction_mk, weightedOrbitFunction_mk]
    have hconj : χ (x⁻¹ * δ * x) = χ δ := by
      rw [map_mul, map_mul, map_inv, mul_comm (χ x)⁻¹ (χ δ), mul_assoc, inv_mul_cancel,
        mul_one]
    rw [hconj]
    ring

/-- Multiplying the test function by a character of `G` multiplies the orbital integral at `δ`
by its value at `δ`. -/
theorem orbitalIntegral_mul_character {G : Type uG} [Group G] (δ : G)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))) (f : G → ℂ)
    (χ : G →* ℂˣ) :
    orbitalIntegral δ ν (fun g => f g * (χ g : ℂ)) = (χ δ : ℂ) * orbitalIntegral δ ν f := by
  unfold orbitalIntegral twistedOrbitalIntegral
  rw [← integral_const_mul]
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h x =>
    rw [twistedOrbitFunction_mk, twistedOrbitFunction_mk]
    simp only [MonoidHom.id_apply]
    have hconj : χ (x⁻¹ * δ * x) = χ δ := by
      rw [map_mul, map_mul, map_inv, mul_comm (χ x)⁻¹ (χ δ), mul_assoc, inv_mul_cancel,
        mul_one]
    rw [hconj]
    ring

end Helpers

section Matching

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
  [FiniteDimensional F E] {d m : ℕ}
variable [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
variable [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- The `κ`-orbital integral of `φ · (χ ∘ det)` at `γ` is `χ(det γ)` times that of `φ`. -/
theorem kappaOrbitalIntegral_mul_det (κ : Fˣ →* Circle) {n : ℕ} (γ : GeneralLinear n F)
    (ν : Measure (LeftQuotient (glCentralizer γ))) (φ : GeneralLinear n F → ℂ)
    (χ : Fˣ →* ℂˣ) :
    kappaOrbitalIntegral κ γ ν (fun g => φ g * (χ (GeneralLinear.determinant g) : ℂ)) =
      (χ (GeneralLinear.determinant γ) : ℂ) * kappaOrbitalIntegral κ γ ν φ := by
  unfold kappaOrbitalIntegral
  split_ifs with h
  · exact weightedOrbitalIntegral_mul_classFunction _ γ h ν φ (χ.comp GeneralLinear.determinant)
  · rw [mul_zero]

/-- Matching is preserved by the weights `χ ∘ det` on `GL_{md}(F)` and `χ ∘ N_{E/F} ∘ det` on
`GL_m(E)`. -/
theorem AreKappaMatching.mul_det (b : Module.Basis (Fin d) F E) (κ : Fˣ →* Circle)
    (σ₀ : E ≃ₐ[F] E) (e₀ : E) (μG : Measure (GeneralLinear (m * d) F))
    (μH : Measure (GeneralLinear m E)) (φ : GeneralLinear (m * d) F → ℂ)
    (f : GeneralLinear m E → ℂ) (χ : Fˣ →* ℂˣ)
    (h : AreKappaMatching b κ σ₀ e₀ μG μH φ f) :
    AreKappaMatching b κ σ₀ e₀ μG μH
      (fun g => φ g * (χ (GeneralLinear.determinant g) : ℂ))
      (fun g => f g *
        ((χ.comp (LocalClassField.normUnits F E)).comp GeneralLinear.determinant g : ℂ)) := by
  intro γ hγ μTH _ _ μTG _ _ νH νG hH hG hmeas
  have hγm := h γ hγ μTH μTG νH νG hH hG hmeas
  rw [kappaOrbitalIntegral_mul_det, orbitalIntegral_mul_character, ← hγm,
    determinant_restrictionEmbedding]
  simp only [MonoidHom.coe_comp, Function.comp_apply]
  ring

end Matching

/-- Henniart–Herb, Proposition 4.5 (b): character twists of a `κ`-lift. -/
theorem cyclicInductionTwistLift : CyclicInductionTwistLiftStatement.{u, v, uV, uW} := by
  intro F _ _ _ _ E _ _ _ _ _ _ _ σ₀ d m κ b e₀ V _ _ W _ _ τ hτ π hπ A c χ hχ
  dsimp only
  intro hτχ hπχ hlift
  have := LocalFieldTopology.generalLinear_t2Space F (m * d)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
  have := LocalFieldTopology.generalLinear_t2Space E m
  have := LocalFieldTopology.generalLinear_locallyCompactSpace E m
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
  let χG : GeneralLinear (m * d) F →* ℂˣ := χ.comp GeneralLinear.determinant
  let χH : GeneralLinear m E →* ℂˣ :=
    (χ.comp (LocalClassField.normUnits F E)).comp GeneralLinear.determinant
  have hχlc := isLocallyConstant_units_character χ hχ
  have hN : Continuous (LocalClassField.normUnits F E) :=
    (continuous_algebraNorm_of_moduleTopology (F := F) (E := E)).units_map (Algebra.norm F)
  have hχG : IsLocallyConstant (fun g => (χG g : ℂ)) :=
    hχlc.comp_continuous Matrix.GeneralLinearGroup.continuous_det
  have hχH : IsLocallyConstant (fun g => (χH g : ℂ)) :=
    hχlc.comp_continuous (hN.comp Matrix.GeneralLinearGroup.continuous_det)
  obtain ⟨hc, ⟨hA0, hAint⟩, htrace⟩ := hlift
  refine ⟨hc, ⟨hA0, fun g => ?_⟩, ?_⟩
  · ext v
    have hv := LinearMap.congr_fun (hAint g) v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hv ⊢
    change (χG g : ℂ) • π g (A v) = _ • A ((χG g : ℂ) • π g v)
    rw [hv, map_smul]
    exact smul_comm _ _ _
  · let : MeasurableSpace (GeneralLinear (m * d) F) := borel _
    have : BorelSpace (GeneralLinear (m * d) F) := ⟨rfl⟩
    let : MeasurableSpace (GeneralLinear m E) := borel _
    have : BorelSpace (GeneralLinear m E) := ⟨rfl⟩
    intro μG _ μH _ φ f hφ hf hmatch
    let φ' := schwartzBruhatWeight (fun g => (χG g : ℂ)) hχG φ
    let f' := schwartzBruhatWeight (fun g => (χH g : ℂ)) hχH f
    have hφ' : IsRegularSupported (φ' : GeneralLinear (m * d) F → ℂ) := fun g hg =>
      hφ g (left_ne_zero_of_mul hg)
    have hf' : ∀ h : GeneralLinear m E, f' h ≠ 0 →
        IsRegularSemisimple (restrictionEmbedding b m h) := fun h hh =>
      hf h (left_ne_zero_of_mul hh)
    have hmatch' : AreKappaMatching b κ σ₀ e₀ μG μH φ' f' :=
      AreKappaMatching.mul_det b κ σ₀ e₀ μG μH φ f χ hmatch
    change twistedDistribution μG (twist χG π) hπχ A φ =
      c * Character.distribution μH (twist χH τ) hτχ f
    rw [twistedDistribution_twist_eq_weight μG χG hχG π hπ hπχ,
      distribution_twist_eq_weight μH χH hχH τ hτ hτχ]
    exact htrace μG μH φ' f' hφ' hf' hmatch'

section RealPower

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]

/-- `|x|_E^s = |N_{E/F}(x)|_F^s` on `Eˣ`, for the residue-normalized absolute values. -/
theorem realPowerCharacter_fieldNormUnits_norm (s : ℝ) :
    realPowerCharacter (Plancherel.fieldNormUnits E) s =
      (realPowerCharacter (Plancherel.fieldNormUnits F) s).comp
        (LocalClassField.normUnits F E) := by
  ext y
  simp only [coe_realPowerCharacter, MonoidHom.coe_comp, Function.comp_apply,
    Plancherel.fieldNormUnits_val]
  rw [← TwistedLocalDescent.residueNormalizedAbsoluteValue_norm (F := F) (E := E) (y : E)]
  rfl

/-- The `ν^s` case of Henniart–Herb, Proposition 4.5 (b): if `π` is a `κ`-lift of `τ`, then
`|det|_F^s ⊗ π` is a `κ`-lift of `|det|_E^s ⊗ τ`, with the same operator and constant. -/
theorem IsKappaLift.realPowerTwist {σ₀ : E ≃ₐ[F] E} {d m : ℕ} {κ : Fˣ →* Circle}
    {b : Module.Basis (Fin d) F E} {e₀ : E}
    {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]
    {τ : Representation ℂ (GeneralLinear m E) W} {hτ : IsAdmissible τ}
    {π : Representation ℂ (GeneralLinear (m * d) F) V} {hπ : IsAdmissible π}
    {A : Module.End ℂ V} {c : ℂ}
    (h :
      haveI := LocalFieldTopology.generalLinear_t2Space F (m * d)
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_t2Space E m
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E m
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
      IsKappaLift b κ σ₀ e₀ τ hτ π hπ A c) (s : ℝ)
    (hτs : IsAdmissible (Langlands.realPowerTwist (determinantNorm E m) s τ))
    (hπs : IsAdmissible (Langlands.realPowerTwist (determinantNorm F (m * d)) s π)) :
    haveI := LocalFieldTopology.generalLinear_t2Space F (m * d)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
    haveI := LocalFieldTopology.generalLinear_t2Space E m
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E m
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
    IsKappaLift b κ σ₀ e₀ (Langlands.realPowerTwist (determinantNorm E m) s τ) hτs
      (Langlands.realPowerTwist (determinantNorm F (m * d)) s π) hπs A c := by
  let χ : Fˣ →* ℂˣ := realPowerCharacter (Plancherel.fieldNormUnits F) s
  have hχ : Continuous (fun x : Fˣ => (χ x : ℂ)) :=
    ((Plancherel.fieldNormUnits_isLocallyConstant F).comp
      fun t : Units NNReal =>
        (positiveUnitsToComplex (Units.map (NNReal.rpowMonoidHom s) t) : ℂ)).continuous
  have hE : Langlands.realPowerTwist (determinantNorm E m) s τ =
      twist ((χ.comp (LocalClassField.normUnits F E)).comp GeneralLinear.determinant) τ := by
    unfold Langlands.realPowerTwist
    congr 1
    rw [← realPowerCharacter_fieldNormUnits_norm (F := F) (E := E) s]
    rfl
  have hF : Langlands.realPowerTwist (determinantNorm F (m * d)) s π =
      twist (χ.comp GeneralLinear.determinant) π := rfl
  revert hτs hπs
  rw [hE, hF]
  intro hτs hπs
  exact cyclicInductionTwistLift F E σ₀ d m κ b e₀ V W τ hτ π hπ A c χ hχ hτs hπs h

end RealPower

end Langlands.BaseChange
