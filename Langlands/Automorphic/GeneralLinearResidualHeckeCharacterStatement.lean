import Langlands.Automorphic.GeneralLinearResidualIsobaricHeckeDataStatement

/-! # Spherical Hecke characters of noncuspidal discrete general linear representations

The unramified consequence of Langlands's cuspidal support theorem for a noncuspidal
irreducible closed subrepresentation `P` of canonical `L²([GL_n])`. There are at least two
actual cuspidal classes, of total rank `n`, such that at almost every finite place every
spherical Hecke character carried by the spherical vectors of `P` takes the standard values of
the sum of their Satake parameters. The proposition asserts no existence of a spherical vector.
See the paired Markdown for the sources. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped BigOperators CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme Langlands.Unramified
open RestrictionSplitCentre

local instance (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance (F : Type) [Field F] (n : ℕ) :
    LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin n))
  inferInstance

/-- Let `P` be an irreducible closed invariant subspace of `L²([GL_{r+1}])` for the canonical
measure, not contained in the cuspidal subspace. There are at least two actual cuspidal classes
`c j`, of total rank `r + 1`, with attached spectral systems `t j` and a spectral system `s`
of rank `r + 1` with the Euler polynomials of their sum, such that at every finite place `p`
outside the exceptional set of `s`, every spherical Hecke character carried by `P` takes on
the standard double cosets the standard values of the eigenvalues of `s` at `p`. -/
def GeneralLinearResidualHeckeCharacterStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (r : ℕ),
    let G := GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)
    let hG := isConnectedReductive_generalLinear F (Fin (r + 1))
    ∀ (P : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))),
      Langlands.Analysis.IsIrreducibleSubrepresentation
        (canonicalL2RightAction F G centralSplitTorusCharacter hG) P →
      ¬ P ≤ canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter parabolicDynamic hG →
      ∃ (m : ℕ) (c : Fin m → PositiveRankCuspidalClass F)
        (t : ∀ j, SpectralSystem (Global.FinitePlace F) (c j).rank)
        (s : SpectralSystem (Global.FinitePlace F) (r + 1)),
        1 < m ∧ (∑ j, (c j).rank) = r + 1 ∧
        (∀ j, PositiveRankCuspidalClass.HasSpectralSystem.{0, 0} (c j) (t j)) ∧
        (SpectralSystem.finiteSum t).SameEulerPolynomials s ∧
        ∀ (p : Global.FinitePlace F) (hp : p ∉ s.exceptional)
          (χ : SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ),
          HasSphericalHeckeCharacterOn (canonicalL2LocalAction F r p) P χ →
          ∀ i : Fin (r + 2),
            χ (standardHeckeElement (CompletionPadic.padicField p) r i) =
              standardHeckeScalar (CompletionPadic.padicField p) (s.eigenvalues p hp) i

end Langlands.Automorphic.DiscreteHeckeIsolation
