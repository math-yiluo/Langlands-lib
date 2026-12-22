import Langlands.ClassFieldTheory.Global.AbsoluteLocalWeilMap
import Langlands.Endoscopy.TwistedConjugacy
import Langlands.Galois.QuadraticPatchingStatement

/-! # The vanishing test for a permutation torus in Arthur III, Lemma 8.2 -/

open Langlands.Global Langlands.Global.CompletionPadic Langlands.Global.AdelicFunctoriality
open Langlands.Global.AdelicFunctoriality.FiniteExtension (SplitsCompletelyAt)
open Langlands.ClassFieldTheory.Global Langlands.Endoscopy.TwistedConjugacy Filter
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Ordinary.Local

universe u v w

set_option maxHeartbeats 800000 in
/-- For a torus with permutation coordinates over a Galois layer of `E`, a continuous
Weil cocycle is neutral if tested at almost all degree-one places of `E`. Equivalently
one can test at the places over split primes in a given Galois extension `E/F`, with
arbitrary finite exclusions. -/
def PermutationWeilDetectionStatement : Prop :=
  ∀ (c : FundamentalClass.ClassFamily.{u}) (E : Type u) [Field E] [NumberField E]
    (Ω : Type u) [Field Ω] [Algebra E Ω] (h : FundamentalClass.Restriction c)
    (S : WeilMapSystem c E Ω h), (∀ L, Function.Surjective (S.toLevel L)) →
    ∀ θ : ∀ v : FinitePlace E, Langlands.Weil.Local.localWeilGroup (padicField v) →ₜ* S.WeilGroup,
      (∀ v, S.IsLocalWeilMap v (θ v)) →
      ∀ (K : FiniteGaloisIntermediateField E Ω)
        (A : Type w) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
        [MulDistribMulAction S.WeilGroup A] [MulDistribMulAction (K ≃ₐ[E] K) A]
        (I : Type v) [MulAction (K ≃ₐ[E] K) I] (e : A ≃ₜ* (I → ℂˣ)),
        (∀ (g : K ≃ₐ[E] K) (a : A) (i : I), e (g • a) i = e a (g⁻¹ • i)) →
        let π := (RelativeWeilGroup.projection c E K).comp (S.levelHom K)
        (∀ g : S.WeilGroup, ∀ a : A, g • a = π g • a) →
        ∀ z : Cocycle S.WeilGroup A, Continuous z.val →
          let localNeutral := fun v : FinitePlace E =>
            ∃ a : A, ∀ g, z.val (θ v g) = a⁻¹ * (θ v g • a)
          let trivialClass := Quotient.mk (cohomologySetoid S.WeilGroup A) z = neutral S.WeilGroup A
          ((∀ᶠ v : FinitePlace E in cofinite, v.asIdeal.absNorm.Prime → localNeutral v) ↔
            trivialClass) ∧
          ∀ (F : Type u) [Field F] [NumberField F] [Algebra F E] [IsGalois F E]
            (V : Finset (FinitePlace F)) (B : Finset (FinitePlace E)),
            ((∀ v ∉ B, v.under (𝓞 F) ∉ V → SplitsCompletelyAt (N := E) (v.under (𝓞 F)) →
              localNeutral v) ↔ trivialClass)

end Langlands.Stabilization.Ordinary.Local
