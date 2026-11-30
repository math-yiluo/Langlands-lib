import Langlands.Automorphic.DivisionAlgebraHeckeClassFinitenessStatement

/-! # A uniform level at one place for the summands of `L²([G'])` with prescribed components

Let `E` be a number field, `A` a central division algebra of dimension `n² = (r + 1)²` over `E`
and `G' = Aˣ` its unit group scheme. Fix a finite set `Ω` of finite places at each of which
`E_v ⊗ A` is a division algebra or a matrix algebra, charts `E_p ⊗ A ≃ M_n(E_p)` at the finite
places `p ∉ Ω`, characters `χ_p` of the spherical Hecke algebras of `GL_n(E_p)` for `p ∉ Ω`, and an
irreducible representation `σ` of the archimedean points `G'(E_∞)` on a Hilbert space. The
proposition `DivisionOutsideComponentsPlaceLevelStatement` asserts that for every `v ∈ Ω` there is
one open subgroup `U` of `G'(E_v)` such that every irreducible closed invariant subspace of
`L²([G'])` with spherical Hecke character `χ_p` at every finite place `p ∉ Ω` and containing an
isometric `G'(E_∞)`-equivariant copy of `σ` contains a nonzero vector fixed by `U`.

This is the local content of the Corollary of Deligne–Kazhdan–Vignéras 1984, B.1.e (printed
p. 81), for the group `GL(1, A) = G'`, at one place of `Ω`, with the components outside `Ω`
prescribed through their Hecke characters and archimedean type. The paired Markdown gives the
argument. The module states the proposition and contains no proof. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.Global Langlands.GroupScheme Langlands.Automorphic.DiscreteHeckeIsolation

/-- **A uniform level at each place of `Ω` for the summands with prescribed components off `Ω`**
(after Deligne–Kazhdan–Vignéras, B.1.e, Corollary). Let `E` be a number field, `r : ℕ`, and `A`
a central division algebra over `E` of dimension `(r + 1)²` whose unit group scheme `G'` is
connected reductive. Let `Ω` be a finite set of finite places such that at every `v ∈ Ω` the
algebra `E_v ⊗[E] A` is a division algebra or is isomorphic to `M_{r+1}(E_v)`, let `s` be charts
`E_p ⊗[E] A ≃ M_{r+1}(E_p)` at the finite places `p ∉ Ω`, let `χ p hp` be a character of the
spherical Hecke algebra of `GL_{r+1}(E_p)` for every finite place `p ∉ Ω`, and let `σ` be a
representation of `G'(E_∞)` on a complex Hilbert space `H` whose only closed invariant subspaces
are `0` and `H ≠ 0`. Then for every `v ∈ Ω` there is an open subgroup `U` of the local points
`G'(E_v)` with the following property. Let `T` be a closed `G'(𝔸_E)`-invariant subspace of
`L²([G'])` (canonical measure, right regular representation) without closed invariant subspaces
other than `0` and `T`, such that

* at every finite place `p ∉ Ω`, `T` has spherical Hecke character `χ p hp` for the action
  `divisionL2LocalAction hG' p (s p hp)` of `GL_{r+1}(E_p)` (`HasSphericalHeckeCharacterOn`);
* some linear isometry `H → L²([G'])` with values in `T` intertwines `σ` with the right
  translations by the points of `G'(E_∞)` (included in `G'(𝔸_E)` with finite component `1`).

Then `T` contains a nonzero vector fixed by the right translations by the points of `U`
(included in `G'(𝔸_E)` at the place `v`, with component `1` at every other place). -/
def DivisionOutsideComponentsPlaceLevelStatement : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (r : ℕ)
    (A : Type) [Ring A] [Algebra E A] [FiniteDimensional E A],
      Algebra.IsCentral E A → Module.finrank E A = (r + 1) ^ 2 →
      (∀ a : A, a ≠ 0 → IsUnit a) →
      ∀ (hG' : IsConnectedReductive (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))
        (Ω : Finset (Langlands.Global.FinitePlace E)),
        (∀ v ∈ Ω, (∀ a : FiniteCompletion E v ⊗[E] A, a ≠ 0 → IsUnit a) ∨
          Nonempty (FiniteCompletion E v ⊗[E] A ≃ₐ[FiniteCompletion E v]
            Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E v))) →
        ∀ (s : ∀ p : Langlands.Global.FinitePlace E, p ∉ Ω →
            (FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
              Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p)))
          (χ : ∀ p : Langlands.Global.FinitePlace E, p ∉ Ω →
            (Unramified.SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ))
          (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
          (σ : Representation ℂ (InfiniteAdelicGroupPoints E
            (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))) H),
          Langlands.Analysis.IsIrreducibleSubrepresentation σ ⊤ →
          ∀ v ∈ Ω, ∃ U : Subgroup (PlaceGroupPoints E
              (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) (.inr v)),
            IsOpen (U : Set (PlaceGroupPoints E
              (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) (.inr v))) ∧
            ∀ T : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
                (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))),
              Langlands.Analysis.IsIrreducibleSubrepresentation
                (RestrictionSplitCentre.canonicalL2RightAction E
                  (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
                  centralSplitTorusCharacter hG') T →
              (∀ (p : Langlands.Global.FinitePlace E) (hp : p ∉ Ω),
                HasSphericalHeckeCharacterOn (divisionL2LocalAction hG' p (s p hp)) T (χ p hp)) →
              (∃ f : H →ₗᵢ[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
                  (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))),
                (∀ x : H, f x ∈ T) ∧
                ∀ (g : InfiniteAdelicGroupPoints E
                    (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))) (x : H),
                  f (σ g x) =
                    RestrictionSplitCentre.canonicalL2RightAction E
                      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
                      centralSplitTorusCharacter hG'
                      (AdelicGroupPoints.ofInfinite E
                        (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) g) (f x)) →
              ∃ x ∈ T, x ≠ 0 ∧ ∀ b ∈ U,
                RestrictionSplitCentre.canonicalL2RightAction E
                  (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
                  centralSplitTorusCharacter hG'
                  (AdelicGroupPoints.ofPlace E
                    (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) (.inr v) b) x = x

end Langlands.Automorphic.DivisionHeckeClass
