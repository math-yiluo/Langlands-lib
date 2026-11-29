import Langlands.Automorphic.DivisionAlgebraHeckeClassFinitenessStatement

/-! # Finiteness of a Hecke class on a division algebra, relative to a division summand

Let `E` be a number field, `A` a central division algebra of dimension `(r + 1)²` over `E` and
`G' = Aˣ` its unit group scheme. Fix a finite set `Ω` of finite places, algebra isomorphisms
`E_p ⊗ A ≃ M_{r+1}(E_p)` for the finite places `p ∉ Ω` and `E_∞ ⊗ A ≃ M_{r+1}(E_∞)`, and an
irreducible closed invariant subspace `T₀` of `L²([G'])`. A closed subspace `T` of `L²([G'])` is
in the Hecke class of `T₀` off `Ω` if at every finite place outside `Ω` it has the same spherical
Hecke character as `T₀`, and at the archimedean place it contains an isometric copy of an
irreducible constituent of `T₀`. The proposition
`DivisionAlgebraRelativeHeckeClassFinitenessStatement` asserts that, when `T₀` is infinite
dimensional and `E_v ⊗ A` is a division algebra or a matrix algebra at every `v ∈ Ω`, only
finitely many members of a Hilbert sum decomposition of `L²([G'])` into irreducible closed
invariant subspaces are in the Hecke class of `T₀` off `Ω`.

It is the variant of `DivisionAlgebraHeckeClassFinitenessStatement` in which the reference
representation lives on the division algebra instead of `GL_n`. It is derived from
Deligne–Kazhdan–Vignéras 1984, B.1.d–e, with the global functional equation of
Godement–Jacquet 1972; the paired Markdown gives the argument. The module defines the relative
Hecke class and states the proposition. It contains no proof. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.Global Langlands.GroupScheme Langlands.Automorphic.DiscreteHeckeIsolation

section RelativeHeckeClass

variable {E : Type} [Field E] [NumberField E] {A : Type} [Ring A] [Algebra E A]
  [FiniteDimensional E A] {r : ℕ}

/-- The closed subspace `T` of `L²([G'])` is in the Hecke class of the subspace `T₀` off the
finite set `Ω` of finite places, for the charts `s` (at the finite places outside `Ω`) and
`sInf` (archimedean):

* at every finite place `p ∉ Ω` there is a character `χ` of the spherical Hecke algebra of
  `GL_{r+1}(E_p)` such that `T` and `T₀`, for the action `divisionL2LocalAction hG' p (s p hp)`,
  have nonzero vectors fixed by `GL_{r+1}(𝒪_p)` on which the Hecke algebra acts by `χ`
  (`HasSphericalHeckeCharacterOn`);
* some closed `GL_{r+1}(E_∞)`-invariant subspace `W ≤ T₀`, with no closed invariant subspace other
  than `0` and `W` for `divisionL2InfiniteAction hG' sInf`, admits a linear isometry into `T`
  intertwining that action with itself. -/
def IsInDivisionHeckeClass
    (hG' : IsConnectedReductive (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))
    (T₀ : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))))
    (Ω : Finset (Langlands.Global.FinitePlace E))
    (s : ∀ p : Langlands.Global.FinitePlace E, p ∉ Ω →
      (FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
        Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p)))
    (sInf : InfiniteAdeleRing E ⊗[E] A ≃ₐ[InfiniteAdeleRing E]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (InfiniteAdeleRing E))
    (T : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))))) : Prop :=
  (∀ (p : Langlands.Global.FinitePlace E) (hp : p ∉ Ω),
    ∃ χ : Unramified.SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ,
      HasSphericalHeckeCharacterOn (divisionL2LocalAction hG' p (s p hp)) T χ ∧
        HasSphericalHeckeCharacterOn (divisionL2LocalAction hG' p (s p hp)) T₀ χ) ∧
  ∃ W : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))),
    W ≤ T₀ ∧
    Langlands.Analysis.IsIrreducibleSubrepresentation (divisionL2InfiniteAction hG' sInf) W ∧
    ∃ f : W →ₗᵢ[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
        (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))),
      (∀ x : W, f x ∈ T) ∧
      ∀ (g : InfiniteAdelicGL E (r + 1)) (x y : W),
        (y : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
            (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))) =
          divisionL2InfiniteAction hG' sInf g x →
        f y = divisionL2InfiniteAction hG' sInf g (f x)

end RelativeHeckeClass

/-- **Finiteness of the Hecke class of an infinite-dimensional automorphic representation of a
division algebra** (Deligne–Kazhdan–Vignéras, B.1.d–e). Let `E` be a number field, `r : ℕ` and
`A` a central division algebra over `E` of dimension `(r + 1)²` whose unit group scheme `G'` is
connected reductive. Let `Ω` be a finite set of finite places such that at every `v ∈ Ω` the
algebra `E_v ⊗[E] A` is a division algebra or is isomorphic to `M_{r+1}(E_v)`, and let `s` be
charts `E_p ⊗[E] A ≃ M_{r+1}(E_p)` at the finite places `p ∉ Ω` and `sInf` a chart
`E_∞ ⊗[E] A ≃ M_{r+1}(E_∞)`. Let `T₀` be an infinite-dimensional closed `G'(𝔸_E)`-invariant
subspace of `L²([G'])` without closed invariant subspaces other than `0` and itself. Then for
every family `P` of closed `G'(𝔸_E)`-invariant subspaces of `L²([G'])` without closed invariant
subspaces other than `0` and themselves whose inclusions form a Hilbert sum, only finitely many
members `P i` are in the Hecke class of `T₀` off `Ω` (`IsInDivisionHeckeClass`). -/
def DivisionAlgebraRelativeHeckeClassFinitenessStatement : Prop :=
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
          (sInf : InfiniteAdeleRing E ⊗[E] A ≃ₐ[InfiniteAdeleRing E]
            Matrix (Fin (r + 1)) (Fin (r + 1)) (InfiniteAdeleRing E))
          (T₀ : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
            (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))))),
          Langlands.Analysis.IsIrreducibleSubrepresentation
            (RestrictionSplitCentre.canonicalL2RightAction E
              (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
              centralSplitTorusCharacter hG') T₀ →
          ¬ FiniteDimensional ℂ T₀ →
          ∀ (I : Type) (P : I → Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
            (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))))),
          (∀ i, Langlands.Analysis.IsIrreducibleSubrepresentation
            (RestrictionSplitCentre.canonicalL2RightAction E
              (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
              centralSplitTorusCharacter hG') (P i)) →
          IsHilbertSum ℂ (fun i => P i) (fun i => (P i).subtypeₗᵢ) →
          {i : I | IsInDivisionHeckeClass hG' T₀ Ω s sInf (P i)}.Finite

end Langlands.Automorphic.DivisionHeckeClass
