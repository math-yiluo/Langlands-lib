import Langlands.Endoscopy.Parameter.ConjugatePairing
import Langlands.Endoscopy.Parameter.QuadraticWeilLift
import Langlands.ClassFieldTheory.Local.CommonClosureExistenceProof
import Langlands.ClassFieldTheory.Local.ReciprocitySystemUniquenessProof
import Langlands.LocalFactor.NonabelianSystemExistsProof
import Langlands.LocalFactor.NonabelianUniquenessProof
import Langlands.LocalFactor.CommonClosureIntermediateWeil

/-! # Modified gamma with intrinsic common-closure normalization -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Weil.Local
open Langlands.Endoscopy.LocalFactor

universe u v
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F) {N : ℕ}

/-- The normalized reciprocity family and the associated epsilon system, simultaneously
on all finite intermediate fields of the fixed closure. -/
def normalizedSystem : {z : ReciprocityFamily F × NonabelianSystem.Assignment.{u,v} F //
    NonabelianSystem.IsSystem F z.1 z.2} :=
  let h := LocalClassField.commonClosureReciprocityExistence p F F.canonicalTopologicalData
  let h' := NonabelianSystem.exists_system.{u,v} F h.choose h.choose_spec
  ⟨(h.choose, h'.choose), h'.choose_spec⟩

theorem normalizedSystem_eq (e : ReciprocityFamily F) (ε : NonabelianSystem.Assignment.{u,v} F)
    (hε : NonabelianSystem.IsSystem F e ε) : (normalizedSystem F).val = (e, ε) := by
  obtain ⟨⟨e', ε'⟩, h⟩ := normalizedSystem.{u,v} F
  have he : e' = e := LocalClassField.commonClosureReciprocityUniqueness p F
    F.canonicalTopologicalData e' e h.1 hε.1
  subst e'
  exact Prod.ext rfl (NonabelianSystem.unique F e ε' ε h hε)

/-- A geometric Frobenius in the fixing subgroup, transported from the intermediate field. -/
def parameterFrobenius : GeometricFrobenius F E := by
  let K := E.asPadicField (p := p)
  refine ⟨standaloneWeilEquiv F E (localGeometricFrobenius K), ?_⟩
  rw [standaloneWeilEquiv_normCharacter]
  apply Units.ext
  exact residueNormCharacter_degree_one K.canonicalTopologicalData (localDegree K)
    (localGeometricFrobenius_degree K)

variable (φ : LRep nonarchimedean (weilSubgroup F E) N) (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)

/-- The modified gamma function with the normalized local constants, for fixed character and measure. -/
def normalizedGamma : ℂ → ℂ :=
  let z := normalizedSystem.{u,v} F
  parameterGamma F E φ z.val.1 z.val.2 z.property ψ μ (parameterFrobenius F E)

theorem normalizedGamma_eq (e : ReciprocityFamily F) (ε : NonabelianSystem.Assignment.{u,v} F)
    (hε : NonabelianSystem.IsSystem F e ε) (Φ : GeometricFrobenius F E) :
    normalizedGamma.{u,v} F E φ ψ μ = parameterGamma F E φ e ε hε ψ μ Φ := by
  have hz : normalizedSystem F = ⟨(e, ε), hε⟩ := Subtype.ext (normalizedSystem_eq F e ε hε)
  refine Eq.trans (congrArg (fun z : {z : ReciprocityFamily F × NonabelianSystem.Assignment.{u,v} F //
    NonabelianSystem.IsSystem F z.1 z.2} =>
    parameterGamma F E φ z.val.1 z.val.2 z.property ψ μ (parameterFrobenius F E)) hz) ?_
  change parameterGamma F E φ e ε hε ψ μ (parameterFrobenius F E) = _
  unfold parameterGamma modifiedGamma pairL weilDeligneL
  rw [WeilDeligne.kernelOperator_eq_of_coset _ _ (frobenius_coset F E Φ (parameterFrobenius F E))]
  simp_rw [conditionalEpsilonValue_eq_of_frobenius F e ε hε E ψ μ _ _ Φ (parameterFrobenius F E)]

/-- Comparison for the normalized function and an actual quadratic lift. -/
theorem normalizedGamma_sign (hfactor : WDCorrectionSubquotientStatement.{0,u,max u v})
    (hsign : GammaSignStatement) (s : QuadraticWeilLift F E)
    (φ' : LRep nonarchimedean (weilSubgroup F E) N)
    (B₁ : ConjugatePairing.{u,v} F E s.action φ) (B₂ : ConjugatePairing.{u,v} F E s.action φ')
    (g : ComplexGL N) (hg : ∀ w, g * artinLambda F E φ w = artinLambda F E φ' w * g) :
    ∃ a : ℂ, (a = 1 ∨ a = -1) ∧ ExtendsAtZero (fun z =>
      normalizedGamma.{u,v} F E φ ψ μ z / normalizedGamma.{u,v} F E φ' ψ μ z) a := by
  let t := normalizedSystem.{u,v} F
  exact parameterGamma_sign F E s.action φ t.val.1 t.val.2 t.property ψ μ hfactor hsign φ'
    B₁ B₂ g hg (parameterFrobenius F E) s.norm_action

end Langlands.Endoscopy.Parameter
