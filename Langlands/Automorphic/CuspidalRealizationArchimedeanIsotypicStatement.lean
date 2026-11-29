import Langlands.Automorphic.DivisionAlgebraHeckeClassFinitenessStatement

/-! # The closure of a cuspidal representation of `GL_n` is isotypic at the archimedean place

Let `E` be a number field, `n = r + 1`, and `S` a cuspidal realization of `GL_n` over `E`, with
`L²` closure `V_S ⊆ L²([GL_n])`. The proposition `CuspidalRealizationArchimedeanIsotypicStatement`
asserts that any two irreducible closed `GL_n(E_∞)`-invariant subspaces of `V_S` are unitarily
equivalent as representations of `GL_n(E_∞)`.

This follows from the factorization `V_S ≅ π_∞ ⊗̂ π^∞` of the irreducible unitary
representation `V_S` of `GL_n(𝔸_E)` (Getz–Hahn 2024, Theorem 6.6.1) and the computation of the
commutant of `π_∞ ⊗ 1` (Folland 2015, Theorem 7.11); the paired Markdown gives the argument. The
module states the proposition and contains no proof. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.Global Langlands.GroupScheme Langlands.Automorphic.DiscreteHeckeIsolation

local instance archimedeanIsotypicGeneralLinearIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance archimedeanIsotypicGeneralLinearLocallyOfFiniteType (F : Type) [Field F] (n : ℕ) :
    LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin n))
  inferInstance

local instance archimedeanIsotypicRationalAddCommGroup (F : Type) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
local instance archimedeanIsotypicContinuousAddCommGroup (F : Type) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
local instance archimedeanIsotypicSmoothAddCommGroup (F : Type) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
local instance archimedeanIsotypicFormsAddCommGroup (F : Type) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
local instance archimedeanIsotypicStableAddCommGroup (F : Type) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (StableAutomorphicFunctions F n) := Submodule.addCommGroup _
local instance archimedeanIsotypicRealizationAddCommGroup (F : Type) [Field F] [NumberField F]
    (n : ℕ) (S : OperatorRealization F n) : AddCommGroup S.Space :=
  Submodule.addCommGroup _

/-- **The closure of a cuspidal representation is isotypic at the archimedean place.** Let `E`
be a number field with compact adele quotient, `r : ℕ`, and `S` a cuspidal realization of
`GL_{r+1}` over `E` trivial on the positive split centre. Let `W₁` and `W₂` be nonzero closed
subspaces of `V_S = cuspidalRealizationClosure E r S ⊆ L²([GL_{r+1}])`, invariant under the right
translations by `GL_{r+1}(E_∞)` (`canonicalL2InfiniteAction E r`) and without closed invariant
subspaces other than `0` and themselves. Then there is a linear isometric equivalence `u` from
`W₁` onto `W₂` intertwining the actions of `GL_{r+1}(E_∞)`: `u y = g · u x` whenever
`y = g · x`. -/
def CuspidalRealizationArchimedeanIsotypicStatement : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)] (r : ℕ)
    (S : CuspidalOperatorRealization E r),
    CuspidalPairPoles.IsTrivialOnSplitCentre S →
    ∀ W₁ W₂ : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
        (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)))),
      W₁ ≤ cuspidalRealizationClosure E r S → W₂ ≤ cuspidalRealizationClosure E r S →
      Langlands.Analysis.IsIrreducibleSubrepresentation (canonicalL2InfiniteAction E r) W₁ →
      Langlands.Analysis.IsIrreducibleSubrepresentation (canonicalL2InfiniteAction E r) W₂ →
      ∃ u : W₁ ≃ₗᵢ[ℂ] W₂, ∀ (g : InfiniteAdelicGL E (r + 1)) (x y : W₁),
        (y : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
            (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)))) =
          canonicalL2InfiniteAction E r g x →
        (u y : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
            (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)))) =
          canonicalL2InfiniteAction E r g (u x)

end Langlands.Automorphic.DivisionHeckeClass
