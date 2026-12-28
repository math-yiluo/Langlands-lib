import Langlands.Representation.Exponents.ArbitraryParabolic
import Langlands.Representation.Jacquet.Coinvariants
import Langlands.Representation.Smooth.Definitions
import Langlands.GroupScheme.Absolute.Borel
import Langlands.GroupScheme.Reductive.Basic
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.Topology.Algebra.Group.Quotient

/-! # Ordinary Jacquet vanishing and vector-valued support on rational points -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.CuspidalSupport.GeneralCoefficients

open GroupScheme Aubert.General.RationalPointFamily Aubert.General.RepresentedParabolic

universe u r v w

/-- Cuspidality tested on the point images of the geometric radicals of all
proper rational parabolics, with the ordinary coinvariant quotient. -/
def HasZeroProperJacquetCoinvariants {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} {R : Type r} [CommRing R]
    {V : Type v} [AddCommGroup V] [Module R V]
    (ρ : Representation R (rationalPoints G) V) : Prop :=
  ∀ (P U : GroupScheme (Spec (CommRingCat.of F))) (p : P ⟶ G) (n : U ⟶ P),
    IsParabolicSubgroup p → ¬ IsIso p → LeviSubgroup.IsGeometricUnipotentRadical n →
      Subsingleton (Jacquet.Coinvariants ρ (pointImage (n ≫ p)))

/-- Ordinary standard tests detect cuspidality. For a cuspidal smooth
representation, composing an orbit map with any linear map invariant under
an open subgroup gives compact support modulo the full center. -/
def RationalCuspidalLinearSupportStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G),
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    letI : TopologicalSpace (rationalPoints G) := pointTopology
    ∀ (R : Type r) [CommRing R] (V : Type v) [AddCommGroup V] [Module R V]
      (ρ : Representation R (rationalPoints G) V), IsSmooth ρ →
      (∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G),
        IsMaximalSplitTorus i → ∀ ν : cocharacterLattice T, IsGenericCocharacter i ν →
          (HasZeroProperJacquetCoinvariants ρ ↔
            ∀ I : Finset (SimpleRoot i ν), (∃ α, α ∉ I) →
              Subsingleton (Jacquet.Coinvariants ρ (unipotent i ν I)))) ∧
      (HasZeroProperJacquetCoinvariants ρ →
        ∀ (W : Type w) [AddCommGroup W] [Module R W] (L : V →ₗ[R] W)
          (J : OpenSubgroup (rationalPoints G)), (∀ j ∈ J, ∀ x, L (ρ j x) = L x) →
          ∀ v : V, IsCompact ((QuotientGroup.mk : rationalPoints G →
            rationalPoints G ⧸ Subgroup.center (rationalPoints G)) ''
              Function.support (fun g => L (ρ g v))))

end Langlands.CuspidalSupport.GeneralCoefficients
