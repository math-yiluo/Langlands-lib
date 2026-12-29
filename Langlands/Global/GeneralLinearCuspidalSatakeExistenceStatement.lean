import Langlands.Global.SplitBCGenericParameter

/-!
# Satake parameters of an unramified cuspidal summand of `GL_m`

An irreducible summand of the cuspidal spectrum of `GL_m` over a number field that contains a
nonzero vector fixed by `GL_m(𝒪_v)` at a finite place `v` has a Satake parameter at `v`: the
spherical Hecke operators act on its `GL_m(𝒪_v)`-fixed vectors through a Satake character. The
module states this without proof.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField

set_option autoImplicit false

namespace Langlands.Global.ClassicalMatrixModel

open _root_.Langlands.Global

/-- **Satake parameters of an unramified cuspidal summand of `GL_m`.** Let `P` be an irreducible
summand of the cuspidal spectrum of `GL_m` over a number field `K` and `v` a finite place such
that `P` contains a nonzero vector fixed by `GL_m(𝒪_v)`. Then there is `s ∈ (ℂˣ)^m` such that `P`
has spherical Hecke eigencharacter `generalLinearSatakeCharacter v s` for `GL_m(𝒪_v)` and the upper
triangular Borel subgroup: the spherical Hecke operators of `GL_m(K_v)` act on the
`GL_m(𝒪_v)`-fixed vectors of `P` through the Satake character of `s`. -/
def GeneralLinearCuspidalSatakeExistenceStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (m : ℕ) (D : GeneralLinearCuspidalData K m)
    (P : Submodule ℂ D.space) (v : FinitePlace K),
    D.IsIrreducibleSummand P →
    (∃ x ∈ P, x ≠ 0 ∧ ∀ g ∈ FiniteAdelicGL.localIntegral K m v,
      D.action (GeneralLinearCuspidalData.placeInclusion K m v g) x = x) →
    ∃ s : Fin m → ℂˣ, HasSphericalEigencharacter
      (fun g x => D.action (GeneralLinearCuspidalData.placeInclusion K m v g) x)
      (FiniteAdelicGL.localIntegral K m v).toSubgroup
      (GeneralLinear.upperTriangularSubgroup m (v.adicCompletion K))
      (generalLinearSatakeCharacter v s) (P : Set D.space)

end Langlands.Global.ClassicalMatrixModel
