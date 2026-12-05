import Langlands.BaseChange.ExactNormTwistedMatching
import Langlands.BaseChange.FundamentalLemma
import Langlands.BaseChange.TwistedCharacterRegularValuesReduction
import Langlands.BaseChange.CyclicProductConcordance
import Langlands.LocalField.PadicTowerModuleTopology

/-!
# The fundamental lemma as a twisted matching at exact regular norms

For an unramified cyclic extension `E / F` of `p`-adic fields, the fundamental lemma for
spherical base change (the Library's `fundamentalLemma`) gives, at an exact regular norm, a
twisted matching through scalar extension of the centralizer. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Topology

namespace Langlands.BaseChange

open Langlands.TraceFormula Langlands.QuotientIntegration Langlands.JacquetLanglands
open Langlands.Unramified

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
  [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]

theorem continuous_padicField_algebraMap :
    Continuous (algebraMap F.Carrier E.Carrier) := by
  have := PadicField.padicTowerModuleTopology p F E
  have : FiniteDimensional F.Carrier E.Carrier := by
    have := F.finiteDimensional
    have := E.finiteDimensional
    exact FiniteDimensional.right (Padic p) F.Carrier E.Carrier
  have : ContinuousSMul F.Carrier E.Carrier := IsModuleTopology.toContinuousSMul F.Carrier _
  exact continuous_algebraMap _ _

/-- `GL_m` of a `p`-adic field with its canonical topology is second countable. -/
theorem padicField_generalLinear_secondCountable (P : PadicField.{u} p) (m : ℕ) :
    SecondCountableTopology (GeneralLinear m P.Carrier) := by
  have := P.canonicalTopologicalData.moduleTopology
  have := P.finiteDimensional
  have : ContinuousAdd P.Carrier := IsModuleTopology.toContinuousAdd (Padic p) P.Carrier
  let b := Module.finBasis (Padic p) P.Carrier
  let e : P.Carrier ≃ₗ[Padic p] (Fin (Module.finrank (Padic p) P.Carrier) → Padic p) :=
    b.equivFun
  have he : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have he' : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  let h : P.Carrier ≃ₜ (Fin (Module.finrank (Padic p) P.Carrier) → Padic p) :=
    { e.toEquiv with continuous_toFun := he, continuous_invFun := he' }
  have : SecondCountableTopology P.Carrier := h.isEmbedding.secondCountableTopology
  have : SecondCountableTopology (Matrix (Fin m) (Fin m) P.Carrier) :=
    inferInstanceAs (SecondCountableTopology (Fin m → Fin m → P.Carrier))
  have : SecondCountableTopology (Matrix (Fin m) (Fin m) P.Carrier)ᵐᵒᵖ :=
    (MulOpposite.opHomeomorph (M := Matrix (Fin m) (Fin m) P.Carrier)).symm.isEmbedding.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

/-- For a cyclic extension `E / F` of `p`-adic fields, scalar extension from the centralizer of a
regular semisimple `x ∈ GL_{r+1}(F)` onto the `σ`-twisted centralizer of `δ ∈ GL_{r+1}(E)` with
exact norm `x`, as an isomorphism of topological groups. -/
def padicExactNormCentralizerEquiv (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier) {l r : ℕ}
    (hσ : IsCyclicAlgebra σ l) {x : GeneralLinear (r + 1) F.Carrier}
    {δ : GeneralLinear (r + 1) E.Carrier} (hx : IsRegularSemisimple x)
    (hn : cyclicNorm σ l δ = baseChange F.Carrier E.Carrier (r + 1) x) :
    glCentralizer x ≃ₜ* twistedCentralizer (entrywiseAut σ (r + 1)).toMonoidHom δ :=
  letI := padicField_generalLinear_secondCountable F (r + 1)
  letI := F.canonicalGeneralLinearLocallyCompactSpace (r + 1)
  letI := E.canonicalGeneralLinearLocallyCompactSpace (r + 1)
  letI := PadicField.padicTowerModuleTopology p F E
  exactNormGLCentralizerEquiv (continuous_padicField_algebraMap F E)
    (continuous_entrywiseAut_of_isModuleTopology σ (r + 1))
    (algebraMap F.Carrier E.Carrier).injective
    (fun s => ⟨fun h => RingHom.mem_range.mp (hσ.2.2.2.2 s h),
      fun ⟨k, hk⟩ => hk ▸ σ.commutes k⟩)
    hσ.pow_eq_one hx hn

theorem padicExactNormCentralizerEquiv_apply_val (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier)
    {l r : ℕ} (hσ : IsCyclicAlgebra σ l) {x : GeneralLinear (r + 1) F.Carrier}
    {δ : GeneralLinear (r + 1) E.Carrier} (hx : IsRegularSemisimple x)
    (hn : cyclicNorm σ l δ = baseChange F.Carrier E.Carrier (r + 1) x) (t : glCentralizer x) :
    (padicExactNormCentralizerEquiv F E σ hσ hx hn t : GeneralLinear (r + 1) E.Carrier) =
      baseChange F.Carrier E.Carrier (r + 1) (t : GeneralLinear (r + 1) F.Carrier) :=
  rfl

/-- The fundamental lemma for unramified base change as a twisted matching: at a regular
semisimple `x ∈ GL_{r+1}(F)` and `δ ∈ GL_{r+1}(E)` with exact norm `N(δ) = x`, every spherical
function `φ` on `GL_{r+1}(E)` and its base change `b φ` match through scalar extension of the
centralizer, for the normalized spherical Haar measures. -/
theorem fundamentalLemma_twistedMatchingVia (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier) {l r : ℕ}
    (hσ : IsCyclicAlgebra σ l)
    (hram : E.canonicalTopologicalData.ramificationIndex =
      F.canonicalTopologicalData.ramificationIndex)
    (b : SphericalHeckeAlgebra E r →ₐ[ℂ] SphericalHeckeAlgebra F r)
    (hb : IsUnramifiedBaseChangeHom F E l r b) (φ : SphericalHeckeAlgebra E r)
    {x : GeneralLinear (r + 1) F.Carrier} {δ : GeneralLinear (r + 1) E.Carrier}
    (hx : IsRegularSemisimple x)
    (hn : cyclicNorm σ l δ = baseChange F.Carrier E.Carrier (r + 1) x) :
    TwistedMatchingVia (MonoidHom.id _) (entrywiseAut σ (r + 1)).toMonoidHom x δ
      (padicExactNormCentralizerEquiv F E σ hσ hx hn)
      (sphericalHaar F r) (sphericalHaar E r) ⇑(b φ) ⇑φ := by
  let := padicField_generalLinear_secondCountable F (r + 1)
  let := F.canonicalGeneralLinearLocallyCompactSpace (r + 1)
  let := E.canonicalGeneralLinearLocallyCompactSpace (r + 1)
  let := PadicField.padicTowerModuleTopology p F E
  have hconc := fundamentalLemma.{u, v} p F E σ l r hσ hram b hb φ
  have hassoc : IsNormAssociated σ l δ x := ⟨1, by rw [inv_one, one_mul, mul_one, hn]⟩
  have hconcAt := hconc.2 δ x hassoc hx
  have heF := isClosedEmbedding_glOrbit (K := F.Carrier) hx
  have heE := isClosedEmbedding_twistedOrbitFunction_of_isNormAssociated hσ hassoc hx
  exact twistedMatchingVia_of_concordAt _ _ _ _ _ hx hn hconcAt heF heE
    (b φ).val.locallyConstant.continuous (b φ).val.hasCompactSupport
    φ.val.locallyConstant.continuous φ.val.hasCompactSupport

end Langlands.BaseChange
