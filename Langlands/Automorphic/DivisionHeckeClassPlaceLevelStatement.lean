import Langlands.Automorphic.DivisionAlgebraHeckeClassFinitenessStatement

/-! # A uniform level at one place for the Hecke class of a cuspidal representation on a division algebra

Let `E` be a number field, `A` a central division algebra of dimension `n² = (r + 1)²` over `E`
and `G' = Aˣ` its unit group scheme. Let `S` be a cuspidal realization of `GL_n` over `E`, `Ω` a
finite set of finite places at each of which `E_v ⊗ A` is a division algebra or a matrix
algebra, and fix charts `E_p ⊗ A ≃ M_n(E_p)` at the finite places `p ∉ Ω` and
`E_∞ ⊗ A ≃ M_n(E_∞)`. The proposition `DivisionHeckeClassPlaceLevelStatement` asserts that for
every place `v ∈ Ω` there is one open subgroup `U` of `G'(E_v)` such that every irreducible closed
invariant subspace of `L²([G'])` in the Hecke class of `S` off `Ω` (`IsInHeckeClass`) contains a
nonzero vector fixed by the points of `U`, inserted in `G'(𝔸_E)` at `v`.

This is the bound on the conductors at the places of `Ω` in the Corollary of
Deligne–Kazhdan–Vignéras 1984, B.1.e (printed pp. 80–81), stated for a comparison between `G'` and
`GL_n` through the global functional equations of Godement–Jacquet 1972, Corollary 13.8; the
paired Markdown gives the argument. The module states the proposition and contains no proof. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.Global Langlands.GroupScheme Langlands.Automorphic.DiscreteHeckeIsolation

/-- **A uniform level at each place of `Ω` for the Hecke class** (after Deligne–Kazhdan–Vignéras,
B.1.e, Corollary). Let `E` be a number field with compact adele quotient, `r : ℕ`, `S` a cuspidal
realization of `GL_{r+1}` trivial on the positive split centre, and `A` a central division algebra
over `E` of dimension `(r + 1)²` whose unit group scheme `G'` is connected reductive. Let `Ω` be a
finite set of finite places such that at every `v ∈ Ω` the algebra `E_v ⊗[E] A` is a division
algebra or is isomorphic to `M_{r+1}(E_v)`, and let `s` be charts
`E_p ⊗[E] A ≃ M_{r+1}(E_p)` at the finite places `p ∉ Ω` and `sInf` a chart
`E_∞ ⊗[E] A ≃ M_{r+1}(E_∞)`. Then for every `v ∈ Ω` there is an open subgroup `U` of the local
points `G'(E_v)` such that every nonzero closed `G'(𝔸_E)`-invariant subspace `T` of `L²([G'])`
without closed invariant subspaces other than `0` and `T` that is in the Hecke class of `S` off
`Ω` (`IsInHeckeClass`) contains a nonzero vector fixed by the right translations by the points of
`U` (included in `G'(𝔸_E)` at the place `v`, with component `1` at every other place). -/
def DivisionHeckeClassPlaceLevelStatement : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)] (r : ℕ)
    (S : CuspidalOperatorRealization E r),
    CuspidalPairPoles.IsTrivialOnSplitCentre S →
    ∀ (A : Type) [Ring A] [Algebra E A] [FiniteDimensional E A],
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
            Matrix (Fin (r + 1)) (Fin (r + 1)) (InfiniteAdeleRing E)),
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
              IsInHeckeClass hG' S Ω s sInf T →
              ∃ x ∈ T, x ≠ 0 ∧ ∀ b ∈ U,
                RestrictionSplitCentre.canonicalL2RightAction E
                  (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
                  centralSplitTorusCharacter hG'
                  (AdelicGroupPoints.ofPlace E
                    (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) (.inr v) b) x = x

end Langlands.Automorphic.DivisionHeckeClass
