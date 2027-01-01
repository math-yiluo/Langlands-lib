import Langlands.Endoscopy.Classification.LateCMSigned
import Langlands.Endoscopy.GlobalPacket.Unitary

/-! # Unitary embedding characters with prescribed local components -/

noncomputable section
set_option autoImplicit false
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension Classical
namespace Langlands.Endoscopy.Classification
open Langlands.Global Langlands.Shimura Global.AdelicFunctoriality Late
open NumberField (IsTotallyReal IsTotallyComplex)

/-- For either embedding sign, the local tests admit solutions, and any simultaneous
nonsplit prescription satisfying those tests extends to a unitary embedding datum. -/
def LateCMEmbeddingStatement : Prop :=
  ∀ (K E : Type) [Field K] [NumberField K] [IsTotallyReal K]
    [Field E] [NumberField E] [IsTotallyComplex E] [Algebra K E]
    [Algebra.IsQuadraticExtension K E] (κ : ℂˣ), κ ^ 2 = 1 →
    (∀ (p : FinitePlace K) (q : FinitePlacesAbove E p),
      ∃ δ : (FiniteCompletion E q.val)ˣ →ₜ* ℂˣ, CMRestrictionAt p q.val κ δ) ∧
    ∀ (T : Finset (FinitePlace K)) (t : ∀ p : T, FinitePlacesAbove E p.val),
    (∀ p (q : FinitePlacesAbove E p.val), q = t p) →
    ∀ δ : ∀ p : T, (FiniteCompletion E (t p).val)ˣ →ₜ* ℂˣ,
      (∀ p, CMRestrictionAt p.val (t p).val κ (δ p)) →
      ∃ d : GlobalPacket.Unitary.Datum K E, d.conj = cmConjugation K E ∧ d.κ = κ.val ∧
        (∀ p, d.χ.finiteComponent (t p).val = δ p) ∧
        ∀ q : FinitePlace E, (∀ p, q ≠ (t p).val) →
          (κ = 1 ∨ Algebra.IsUnramifiedAt (𝓞 K) q.asIdeal) → d.χ.IsUnramifiedAt q

end Langlands.Endoscopy.Classification
