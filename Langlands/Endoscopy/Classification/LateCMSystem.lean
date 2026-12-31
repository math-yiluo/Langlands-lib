import Langlands.Endoscopy.Classification.LateCMLines
import Langlands.Endoscopy.Classification.LateCMPrescription
import Langlands.Endoscopy.Classification.LateCMWeights

/-! # Simultaneous globalization of the rank-one unitary parents -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Classification
open Langlands.Automorphic Langlands.Global Langlands.Shimura Langlands.LocalFactor.Archimedean
open Global.AdelicFunctoriality Global.CMHalfWeight Global.CMUnramifiedInfinity
open NumberField (IsTotallyReal IsTotallyComplex)

universe i

/-- Simultaneous CM lines with prescribed nonsplit local characters, base restrictions
and arbitrarily large gaps in any given order at each complex place. -/
def LateCMSystemStatement : Prop :=
  ∀ (K E : Type) [Field K] [NumberField K] [IsTotallyReal K]
    [Field E] [NumberField E] [IsTotallyComplex E] [Algebra K E]
    [Algebra.IsQuadraticExtension K E] [CompactSpace (AdeleQuotient E)],
    let c := (cmConjugation K E).toRingEquiv
    ∀ (I : Type i) [Fintype I] (η : I → HeckeCharacter K) (S : Finset (FinitePlace K))
      (w : ∀ p : S, FinitePlacesAbove E p.val)
      (ρ : I → ∀ p : S, (FiniteCompletion E (w p).val)ˣ →ₜ* ℂˣ)
      (γ : I → (InfiniteAdeles E)ˣ →ₜ* ℂˣ),
      (∀ j, (η j).IsTrivialOnNorm E) → (∀ j, ∀ p ∉ S, (η j).IsUnramifiedAt p) →
      (∀ (p : S) (q : FinitePlacesAbove E p.val), q = w p) →
      (∀ j (p : S) (x : (FiniteCompletion K p.val)ˣ),
        ρ j p (completionUnitInclusion p.val (w p).val x) = (η j).finiteComponent p.val x) →
      (∀ j (x : Ideles K), γ j (infinityProjection (ideleInclusion (L := E) x)) =
        (η j).atInfinity (infinityProjection x)) →
      ∀ (B : ℕ) (a : InfinitePlace E → I → ℕ), (∀ v, Function.Injective (a v)) →
      ∃ (χ : I → HeckeCharacter E) (μ : I → GlobalPacket.FixedClass c 1),
        Function.Injective μ ∧
        (∀ j, Late.CMLine (χ j) (μ j) ∧ HeckeCharacter.comap c (χ j) = (χ j)⁻¹ ∧
          (∀ y : IdeleClasses K, χ j (ideleClassInclusion (L := E) y) = η j y) ∧
          (∀ (p : S) (x : (FiniteCompletion E (w p).val)ˣ),
            (χ j).finiteComponent (w p).val x = ρ j p x) ∧
          ∀ q : FinitePlace E, (∀ p : S, q ≠ (w p).val) → (χ j).IsUnramifiedAt q) ∧
        ∀ v : {t : InfinitePlace E // t.IsComplex}, ∀ j (d : ComplexCharacterData),
          (χ j).HasComplexPlaceParameter v d →
          d.exponent = 0 ∧ (B : ℤ) < d.weight ∧
          ∀ l (e : ComplexCharacterData), (χ l).HasComplexPlaceParameter v e →
            a v.val j < a v.val l → d.weight + B < e.weight

end Langlands.Endoscopy.Classification
