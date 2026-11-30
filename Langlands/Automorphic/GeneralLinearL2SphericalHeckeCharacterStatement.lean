import Langlands.Automorphic.GeneralLinearDiscreteCuspidalHeckeIsolationStatement

/-! # The spherical Hecke character of an irreducible summand of `L²([GL_n])`

At a finite place `p`, the spherical Hecke algebra of `GL_{r+1}(F_p)` acts by a single character
on the vectors fixed by `GL_{r+1}(𝒪_p)` of an irreducible closed invariant subspace `P` of
`L²([GL_{r+1}])`, as soon as `P` has a nonzero such vector. It follows from the commutativity of
the spherical Hecke algebra (Getz–Hahn, Theorem 5.5.2) and Schur's lemma for unitary
representations (Folland, Theorem 3.5), applied to the joint action of the spherical Hecke
algebra at `p` and of `GL_{r+1}` of the adeles away from `p` on the `GL_{r+1}(𝒪_p)`-fixed vectors
of `P`. The paired Markdown gives the argument and the sources. The module states the
proposition and contains no proof. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme
open RestrictionSplitCentre

private local instance (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance (F : Type) [Field F] (n : ℕ) :
    LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin n))
  inferInstance

/-- **An irreducible summand of `L²([GL_{r+1}])` has a spherical Hecke character at every place
where it has a nonzero spherical vector.** Let `F : Type` be a number field, `r : ℕ` and `p` a
finite place of `F`. Let `P` be a nonzero closed `GL_{r+1}(𝔸_F)`-invariant subspace of
`L²([GL_{r+1}])` (canonical measure) with no closed invariant subspace other than `0` and `P`.
If some nonzero vector of `P` is fixed by `GL_{r+1}(𝒪_p)` under the restriction of the right
regular representation to `GL_{r+1}(F_p)`, then there is a character `χ` of the spherical Hecke
algebra of `GL_{r+1}(F_p)` by which the algebra acts on every vector of `P` fixed by
`GL_{r+1}(𝒪_p)`. -/
def GeneralLinearL2SphericalHeckeCharacterStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (p : Langlands.Global.FinitePlace F)
    (P : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))))),
    Langlands.Analysis.IsIrreducibleSubrepresentation
      (canonicalL2RightAction F
        (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))
        centralSplitTorusCharacter (isConnectedReductive_generalLinear F (Fin (r + 1)))) P →
    (∃ x ∈ P, x ≠ 0 ∧ x ∈ Langlands.fixedVectors (canonicalL2LocalAction F r p)
      (Correspondence.sphericalSubgroup (CompletionPadic.padicField p) r)) →
    ∃ χ : Unramified.SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ,
      HasSphericalHeckeCharacterOn (canonicalL2LocalAction F r p) P χ

end Langlands.Automorphic.DiscreteHeckeIsolation
