import Langlands.Shimura.Unitary.HarrisClozelInvolutionStabilityStatement
import Langlands.GroupScheme.Reductive.GeneralLinear
import Langlands.GroupScheme.FiniteAlgebraSplitLocalChart

/-! # The global Jacquet–Langlands transfer for the unit group of a division algebra

Badulescu 2008, Theorem 5.1(a), for `n = 1`: the unit group `Aˣ` of a central division algebra
`A` of dimension `(r + 1)²` over a totally complex number field, in the form used for the
canonical `L²` of the Library. There is a map `𝒢` from the closed irreducible summands of
`L²([Aˣ])` to the closed irreducible summands of `L²([GL_{r+1}])` such that the finite local
constituents of `T` and of `𝒢 T` correspond, through the split charts of the completions of
`A`, at almost all finite places, and such that `𝒢 T` and `𝒢 T'` are isometrically equivalent
only if `T` and `T'` are.

The module defines the group isomorphism `divisionSplitChart` attached to a split chart of a
completion, the local relation `IsSplitConstituentTransfer`, and the proposition
`DivisionGlobalJacquetLanglandsStatement`. The paired Markdown states the sources and the
derivation. The module contains no proof. -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open Langlands.Global Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.Shimura.FiniteUnitary
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Shimura.HarrisClozel

private local instance generalLinearIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance generalLinearLocallyOfFiniteType (F : Type) [Field F] (n : ℕ) :
    LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin n))
  inferInstance

variable {F A : Type} [Field F] [NumberField F] [Ring A] [Algebra F A] [FiniteDimensional F A]

/-- The isomorphism between the local points of the unit group scheme of `A` and of `GL_{r+1}`
at a finite place `p`, given by a split chart `s : F_p ⊗[F] A ≃ₐ M_{r+1}(F_p)` of the completion:
the split chart `FiniteAlgebraUnits.PlaceChart.matrixMulEquiv` onto `GL_{r+1}(F_p)`, followed by
the inverse of the coordinate isomorphism `GroupScheme.GeneralLinear.affinePointsEquiv` of
`GL_{r+1}` (the group isomorphism underlying `GeneralLinearLocalChart.localChart`). -/
def divisionSplitChart {r : ℕ} (p : Langlands.Global.FinitePlace F)
    (s : CompletedAlgebra F A p ≃ₐ[FiniteCompletion F p]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion F p)) :
    PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr p) ≃*
      PlaceGroupPoints F
        (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)) (.inr p) :=
  (FiniteAlgebraUnits.PlaceChart.matrixMulEquiv A p r s).trans
    (GroupScheme.GeneralLinear.affinePointsEquiv (Fin (r + 1)) (CommRingCat.of F)
      (placeCompletion F (.inr p))).symm

/-- **The finite constituents of `ρ` come from those of `ρ'` at almost all split places.**
For representations `ρ` of `Aˣ(𝔸_F)` and `ρ'` of `GL_{r+1}(𝔸_F)`: there is a finite set `bad`
of finite places such that at every finite place `p ∉ bad` the completion `F_p ⊗[F] A` is
isomorphic to `M_{r+1}(F_p)`, and for every such isomorphism `s` and every finite constituent
`τ` of `ρ` at `p`, some finite constituent `σ` of `ρ'` at `p`, pulled back along
`divisionSplitChart p s`, is isomorphic to `τ`. -/
def IsSplitConstituentTransfer {r : ℕ} {V V' : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V']
    (ρ : Representation ℂ (AdelicGroupPoints F (divisionGroup (E := F) (A := A))) V)
    (ρ' : Representation ℂ (AdelicGroupPoints F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))) V') : Prop :=
  ∃ bad : Finset (Langlands.Global.FinitePlace F),
    ∀ p : Langlands.Global.FinitePlace F, p ∉ bad →
      Nonempty (CompletedAlgebra F A p ≃ₐ[FiniteCompletion F p]
        Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion F p)) ∧
      ∀ (s : CompletedAlgebra F A p ≃ₐ[FiniteCompletion F p]
          Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion F p))
        (X : ModuleCat.{0} ℂ)
        (τ : Representation ℂ (PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr p)) X),
        IsFiniteConstituent ρ p X τ →
        ∃ (Y : ModuleCat.{0} ℂ)
          (σ : Representation ℂ (PlaceGroupPoints F
            (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)) (.inr p)) Y),
          IsFiniteConstituent ρ' p Y σ ∧
          Nonempty (Representation.Equiv (σ.comp (divisionSplitChart p s).toMonoidHom) τ)

/-- **Global Jacquet–Langlands transfer for a division algebra** (Badulescu 2008,
Theorem 5.1(a), for `n = 1`). Let `F` be a totally complex number field and `A` a nonzero
central `F`-algebra of dimension `(r + 1)²` in which every nonzero element is a unit. There is a
map `𝒢` from the subrepresentations of the canonical `L²([Aˣ])` to those of the canonical
`L²([GL_{r+1}])` such that for closed irreducible summands `T`, `T'`:

* `𝒢 T` is closed irreducible;
* the finite constituents of `T` come from those of `𝒢 T` at almost all split places
  (`IsSplitConstituentTransfer`);
* if a linear isometric equivalence `𝒢 T ≃ 𝒢 T'` intertwines the actions of `GL_{r+1}(𝔸_F)`,
  then a linear isometric equivalence `T ≃ T'` intertwines the actions of `Aˣ(𝔸_F)`. -/
def DivisionGlobalJacquetLanglandsStatement : Prop :=
  ∀ (F A : Type) [Field F] [NumberField F] [IsTotallyComplex F]
    [Ring A] [Nontrivial A] [Algebra F A] [FiniteDimensional F A] (r : ℕ),
    Algebra.IsCentral F A → (∀ a : A, a ≠ 0 → IsUnit a) →
    Module.finrank F A = (r + 1) ^ 2 →
    let G := divisionGroup (E := F) (A := A)
    let H := GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)
    ∀ (hCST : CentralSplitTorusCharacterStatement.{0}) (hG : IsConnectedReductive G)
      (hH : IsConnectedReductive H),
      ∃ 𝒢 : Subrepresentation (canonicalL2RightAction F G hCST hG) →
          Subrepresentation (canonicalL2RightAction F H hCST hH),
        (∀ T : Subrepresentation (canonicalL2RightAction F G hCST hG),
          IsClosedIrreducible T →
            IsClosedIrreducible (𝒢 T) ∧
            IsSplitConstituentTransfer T.toRepresentation (𝒢 T).toRepresentation) ∧
        ∀ T T' : Subrepresentation (canonicalL2RightAction F G hCST hG),
          IsClosedIrreducible T → IsClosedIrreducible T' →
          (∃ e : Representation.Equiv (𝒢 T).toRepresentation (𝒢 T').toRepresentation,
            Isometry e) →
          ∃ e : Representation.Equiv T.toRepresentation T'.toRepresentation, Isometry e

end Langlands.Shimura.HarrisClozel
