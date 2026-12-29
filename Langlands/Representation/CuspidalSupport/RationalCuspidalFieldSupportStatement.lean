import Langlands.Representation.CuspidalSupport.RationalCuspidalLinearSupportStatement
import Langlands.Representation.Compact.NormalizedAverage
import Langlands.Representation.MatrixCoefficient.Definitions
import Langlands.Representation.Smooth.Contragredient.Definitions
import Langlands.Representation.Category.Basic
import Langlands.AlgebraicGeometry.PointTopology.RationalPointGroups

/-! # Cuspidal admissibility and compact support over general coefficient fields -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.CuspidalSupport.GeneralCoefficients

open GroupScheme Aubert.General.RationalPointFamily Aubert.General.RepresentedParabolic

universe u r v w

/-- Standard tests, cofinal averaging levels, compact averaged and smooth coefficient
supports modulo the center, and admissibility of irreducibles in characteristic
unequal to the residue characteristic. -/
def RationalCuspidalSupportStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G),
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : Smooth G.X.hom := hG.smooth
    letI : TopologicalSpace (rationalPoints G) := pointTopology
    letI : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
    ∀ (k : Type r) [Field k], ringChar k ≠ ringChar 𝓀[F] →
      (∀ U : OpenSubgroup (rationalPoints G), ∃ J : OpenSubgroup (rationalPoints G),
        J ≤ U ∧ IsCompact (J : Set (rationalPoints G)) ∧ Compact.InvertibleProOrder k J.toSubgroup) ∧
      ∀ A : SmoothRep.{r, u, v} k (rationalPoints G),
      (∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G),
        IsMaximalSplitTorus i → ∀ ν : cocharacterLattice T, IsGenericCocharacter i ν →
          (HasZeroProperJacquetCoinvariants A.representation ↔
            ∀ I : Finset (SimpleRoot i ν), (∃ α, α ∉ I) →
              Subsingleton (Jacquet.Coinvariants A.representation (unipotent i ν I)))) ∧
      (HasZeroProperJacquetCoinvariants A.representation →
        (∀ (J : OpenSubgroup (rationalPoints G)) (hc : IsCompact (J : Set (rationalPoints G)))
          (ha : Compact.InvertibleProOrder k J.toSubgroup) (x : A),
          IsCompact ((QuotientGroup.mk : rationalPoints G →
            rationalPoints G ⧸ Subgroup.center (rationalPoints G)) ''
              Function.support (fun g => Compact.normalizedAverage A.representation A.isSmooth
                J.toSubgroup hc ha (A.representation g x)))) ∧
        (∀ (D : Type w) [Finite D] (x : D → A) (ℓ : D → SmoothDual A.representation),
          IsCompact (⋃ d, (QuotientGroup.mk : rationalPoints G →
            rationalPoints G ⧸ Subgroup.center (rationalPoints G)) ''
              Function.support (matrixCoefficient A.representation (ℓ d).val (x d)))) ∧
        (A.IsIrreducible → ∀ K : OpenSubgroup (rationalPoints G),
          FiniteDimensional k (fixedVectors A.representation K.toSubgroup)))

end Langlands.CuspidalSupport.GeneralCoefficients
