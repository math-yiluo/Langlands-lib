import Langlands.ClassFieldTheory.Global.AbsoluteLocalWeilMap
import Langlands.Endoscopy.TwistedConjugacy
import Langlands.Galois.QuadraticPatchingStatement

/-! # The local restriction kernel for cocycles of the global Weil group -/

open Langlands.Global Langlands.Global.CompletionPadic Langlands.Global.AdelicFunctoriality
open Langlands.Global.AdelicFunctoriality.FiniteExtension (SplitsCompletelyAt)
open Langlands.ClassFieldTheory.Global Langlands.Endoscopy.TwistedConjugacy Filter
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Ordinary.Local

universe u v w

set_option maxHeartbeats 800000 in
/-- Inflation from the Galois group of a finite splitting field detects the kernel of
restriction at completely split places. One may omit any finite set of finite places.
A test over almost all degree-one primes upstairs also suffices for inflation. -/
def AbsoluteWeilInflationStatement : Prop :=
  ∀ (c : FundamentalClass.ClassFamily.{u}) (F : Type u) [Field F] [NumberField F]
    (Ω : Type u) [Field Ω] [Algebra F Ω] (h : FundamentalClass.Restriction c)
    (S : WeilMapSystem c F Ω h), (∀ L, Function.Surjective (S.toLevel L)) →
    ∀ θ : ∀ v : FinitePlace F, Langlands.Weil.Local.localWeilGroup (padicField v) →ₜ* S.WeilGroup,
      (∀ v, S.IsLocalWeilMap v (θ v)) →
      ∀ (K : FiniteGaloisIntermediateField F Ω)
        (A : Type w) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
        [MulDistribMulAction S.WeilGroup A] [MulDistribMulAction (K ≃ₐ[F] K) A]
        (I : Type v) (_ : A ≃ₜ* (I → ℂˣ)),
        let π := (RelativeWeilGroup.projection c F K).comp (S.levelHom K)
        (∀ g : S.WeilGroup, ∀ a : A, g • a = π g • a) →
        ∀ z : Cocycle S.WeilGroup A, Continuous z.val →
          let localNeutral := fun v : FinitePlace F =>
            ∃ a : A, ∀ g, z.val (θ v g) = a⁻¹ * (θ v g • a)
          let descends := ∃! d : Cocycle (K ≃ₐ[F] K) A,
            (∀ g, d.val (π g) = z.val g) ∧
              (Quotient.mk (cohomologySetoid (K ≃ₐ[F] K) A) d = neutral (K ≃ₐ[F] K) A ↔
               Quotient.mk (cohomologySetoid S.WeilGroup A) z = neutral S.WeilGroup A)
          ((∀ᶠ w : FinitePlace K in cofinite, w.asIdeal.absNorm.Prime →
            localNeutral (w.under (𝓞 F))) → descends) ∧
          ∀ V : Finset (FinitePlace F),
            ((∀ v ∉ V, SplitsCompletelyAt (N := K) v → localNeutral v) ↔ descends)

end Langlands.Stabilization.Ordinary.Local
