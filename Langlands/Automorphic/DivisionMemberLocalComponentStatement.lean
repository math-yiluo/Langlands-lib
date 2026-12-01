import Langlands.Automorphic.DivisionMemberGammaFactor
import Langlands.Representation.GodementJacquet.Zeta
import Langlands.Representation.Smooth.Definitions
import Mathlib.RepresentationTheory.Irreducible

/-! # The coefficients at a finite place of an irreducible summand of `L²([G'])`

Let `E` be a number field, `A` a central division algebra over `E` with unit group scheme `G'`,
`T` an irreducible closed invariant subspace of `L²([G'])` and `w` a finite place of `E`. The
proposition `DivisionMemberLocalComponentStatement` asserts that there is one irreducible
admissible representation `π` of `(E_w ⊗[E] A)ˣ = G'(E_w)` such that every coefficient of `T`
at `w` (`memberCoefficients`) restricts on `(E_w ⊗[E] A)ˣ` to an element of the span of the
coefficients of `π` (`biSmoothMatrixCoefficients`).

The representation `π` is the space of smooth vectors of the component `T_w` in the
factorization `T ≅ T_∞ ⊗̂ (⊗'_v T_v)` (Getz–Hahn 2024, Theorems 3.10.2, 5.3.9 and 5.7.1). The
module states the proposition and contains no proof. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.Global Langlands.GroupScheme Langlands.HarmonicAnalysis Langlands.GodementJacquet

/-- **The local component at `w` of an irreducible summand of `L²([G'])`.** Let `E` be a number
field, `r : ℕ`, and `A` a central division algebra over `E` of dimension `(r + 1)²` whose unit
group scheme `G'` is connected reductive. Let `T` be a closed `G'(𝔸_E)`-invariant subspace of
`L²([G'])` without closed invariant subspaces other than `0` and `T`, and let `w` be a finite
place of `E`. Give `E_w ⊗[E] A` its module topology over `E_w`. Then there is an irreducible
admissible representation `π` of `(E_w ⊗[E] A)ˣ` such that for every coefficient `f` of `T` at
`w` (`memberCoefficients`), the restriction of `f` to `(E_w ⊗[E] A)ˣ` lies in the span of the
coefficients of `π` (`biSmoothMatrixCoefficients`). -/
def DivisionMemberLocalComponentStatement : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (r : ℕ)
    (A : Type) [Ring A] [Algebra E A] [FiniteDimensional E A],
      Algebra.IsCentral E A → Module.finrank E A = (r + 1) ^ 2 →
      (∀ a : A, a ≠ 0 → IsUnit a) →
      ∀ (hG' : IsConnectedReductive (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))
        (w : Langlands.Global.FinitePlace E)
        (T : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
          (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))))),
        Langlands.Analysis.IsIrreducibleSubrepresentation
          (RestrictionSplitCentre.canonicalL2RightAction E
            (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
            centralSplitTorusCharacter hG') T →
        letI : TopologicalSpace (FiniteCompletion E w ⊗[E] A) :=
          moduleTopology (FiniteCompletion E w) (FiniteCompletion E w ⊗[E] A)
        ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
          (π : Representation ℂ (FiniteCompletion E w ⊗[E] A)ˣ V),
          Langlands.IsAdmissible π ∧ π.IsIrreducible ∧
          ∀ f ∈ memberCoefficients hG' w T,
            (fun u : (FiniteCompletion E w ⊗[E] A)ˣ => f u) ∈ biSmoothMatrixCoefficients π

end Langlands.Automorphic.DivisionHeckeClass
