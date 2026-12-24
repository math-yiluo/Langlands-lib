import Langlands.Representation.Exponents.ArbitraryParabolic
import Langlands.Representation.MatrixCoefficient.ModuloCenter
import Langlands.GroupScheme.Absolute.Borel
import Langlands.GroupScheme.Reductive.Basic
import Mathlib.NumberTheory.LocalField.Basic

/-! # Cuspidality by ordinary coinvariants and support on the central quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme RationalPointFamily

universe u v w

/-- Vanishing of the untwisted coinvariants for the radical of every proper rational
parabolic. This condition uses no choice of Levi subgroup. -/
def HasZeroProperJacquetCoinvariants {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (rationalPoints G) V) : Prop :=
  ∀ (P U : GroupScheme (Spec (CommRingCat.of F))) (p : P ⟶ G) (r : U ⟶ P),
    IsParabolicSubgroup p → ¬ IsIso p → LeviSubgroup.IsGeometricUnipotentRadical r →
      Subsingleton (Jacquet.Coinvariants ρ (pointImage (r ≫ p)))

/-- The image of the nonzero locus of a smooth coefficient in the full central quotient.
The coefficient itself need not descend. -/
def coefficientSupportModCenter {H : Type u} [Group H] [TopologicalSpace H]
    (A : SmoothRep.{0, u, v} ℂ H) (x : A) (ℓ : SmoothDual A.representation) :
    Set (H ⧸ Subgroup.center H) :=
  (QuotientGroup.mk : H → H ⧸ Subgroup.center H) ''
    Function.support (matrixCoefficient A.representation ℓ.val x)

/-- Over a nonarchimedean local field, proper standard radicals suffice for cuspidality.
A finite family of smooth coefficients of a cuspidal representation has compact joint
support on the central quotient. In the irreducible case all open fixed spaces are
finite-dimensional. -/
def RationalCuspidalSupportStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G),
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    letI : TopologicalSpace (rationalPoints G) := pointTopology
    ∀ A : SmoothRep.{0, u, v} ℂ (rationalPoints G),
      (∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G),
        IsMaximalSplitTorus i → ∀ ν : cocharacterLattice T, IsGenericCocharacter i ν →
          (HasZeroProperJacquetCoinvariants A.representation ↔
            ∀ I : Finset (SimpleRoot i ν), (∃ α, α ∉ I) →
              Subsingleton (Jacquet.Coinvariants A.representation (unipotent i ν I)))) ∧
      (HasZeroProperJacquetCoinvariants A.representation →
        (∀ (J : Type w) [Finite J] (x : J → A) (ℓ : J → SmoothDual A.representation),
          IsCompact (⋃ j, coefficientSupportModCenter A (x j) (ℓ j))) ∧
        (A.IsIrreducible → ∀ K : OpenSubgroup (rationalPoints G),
          FiniteDimensional ℂ (fixedVectors A.representation K.toSubgroup)))

end Langlands.Aubert.General.RepresentedParabolic
