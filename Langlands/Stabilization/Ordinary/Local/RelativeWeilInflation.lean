import Langlands.ClassFieldTheory.Global.LocalRelativeWeilMap
import Langlands.Endoscopy.TwistedConjugacy
import Langlands.Galois.QuadraticPatchingStatement

/-! # Local restriction and inflation from the splitting field -/

open Langlands.Global Langlands.Global.CompletionPadic Langlands.Global.AdelicFunctoriality
open Langlands.Global.AdelicFunctoriality.FiniteExtension
open Langlands.ClassFieldTheory.Global Langlands.Endoscopy.TwistedConjugacy Filter
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Ordinary.Local

universe u v w

set_option maxHeartbeats 800000 in
/-- A continuous cocycle of the relative Weil group with values in a complex torus
split by `E` descends to `Gal(E/F)` if it is locally neutral at the places below
almost all degree-one primes of `E`. For the test at all completely split places
outside a finite set this condition on the local classes is also necessary. -/
def RelativeWeilInflationStatement : Prop :=
  ∀ (F E : Type u) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] (c : FundamentalClass.ClassFamily.{u})
    (r : ∀ v : FinitePlace F, ∀ w : FinitePlacesAbove E v,
      Langlands.LocalFactor.RankOne.ReciprocityCandidate (towerPadicField v w.val))
    (ι : ∀ v : FinitePlace F, FinitePlacesAbove E v →
      Langlands.Weil.Local.localWeilGroup (padicField v) →ₜ* RelativeWeilGroup c F E),
    (∀ (v : FinitePlace F) (w : FinitePlacesAbove E v),
      RelativeWeilGroup.IsLocalRelativeWeilMap (c := c) v w.val (r v w) (ι v w)) →
    ∀ (A : Type w) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
      [MulDistribMulAction (RelativeWeilGroup c F E) A] [MulDistribMulAction (E ≃ₐ[F] E) A]
      (I : Type v) (_ : A ≃ₜ* (I → ℂˣ)),
      let π := RelativeWeilGroup.projection c F E
      (∀ g : RelativeWeilGroup c F E, ∀ a : A, g • a = π g • a) →
      ∀ z : Cocycle (RelativeWeilGroup c F E) A, Continuous z.val →
        let localNeutral := fun v : FinitePlace F => ∀ w : FinitePlacesAbove E v,
          ∃ a : A, ∀ g, z.val (ι v w g) = a⁻¹ * (ι v w g • a)
        let descends := ∃! d : Cocycle (E ≃ₐ[F] E) A,
          (∀ g, d.val (π g) = z.val g) ∧
            (Quotient.mk (cohomologySetoid (E ≃ₐ[F] E) A) d = neutral (E ≃ₐ[F] E) A ↔
             Quotient.mk (cohomologySetoid (RelativeWeilGroup c F E) A) z =
               neutral (RelativeWeilGroup c F E) A)
        ((∀ᶠ w : FinitePlace E in cofinite, w.asIdeal.absNorm.Prime →
          localNeutral (w.under (𝓞 F))) → descends) ∧
        ∀ V : Finset (FinitePlace F),
          ((∀ v ∉ V, SplitsCompletelyAt (N := E) v → localNeutral v) ↔ descends)

end Langlands.Stabilization.Ordinary.Local
