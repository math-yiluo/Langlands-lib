import Langlands.Representation.Aubert.General.IrreducibleInductionFiniteLengthStatement
import Langlands.Representation.Aubert.General.DynamicIrreducibleInductionFiniteLengthReduction
import Langlands.Representation.Aubert.General.RationalSupercuspidalInductionFiniteLengthProof

/-!
# Finite length of the actual dynamic normalized induction of irreducibles: proof

The Lemma of Renard VI.6.2 for the actual dynamic parabolics: for every
connected reductive group over a nonarchimedean local field and every
cocharacter `χ`, the actual full-parabolic Haar-normalized induction functor of
`P(χ)(F) = Z(χ)(F) ⋉ U(χ)(F)` sends every irreducible smooth complex
representation of `Z(χ)(F)` to a representation of finite length.

The proof applies the published reduction
`dynamicIrreducibleInductionFiniteLengthReduction` to the published proof
`RationalPointFamily.rationalSupercuspidalInductionFiniteLength` of the
finite-length assertion of Renard VI.5.4, taken at carrier universe
`max (u + 1) uV`.
-/

universe u uV

namespace Langlands.Aubert.General

/-- **Normalized parabolic induction of an irreducible representation has finite
length** (Renard VI.6.2, Lemme). For every nonarchimedean local field `F`, every
connected reductive `G` over `F` and every cocharacter `χ`, the actual normalized
induction functor of `P(χ)(F) = Z(χ)(F) ⋉ U(χ)(F)`, with the pinned point topology
on `G(F)`, sends every irreducible smooth complex representation of `Z(χ)(F)` to a
representation of finite length. The field/group universe `u` and the carrier
universe `uV` are independent; the supercuspidal case (Renard VI.5.4) is used at
carrier universe `max (u + 1) uV`. -/
theorem dynamicInductionIrreducibleFiniteLength :
    DynamicInductionIrreducibleFiniteLengthStatement.{u, uV} :=
  dynamicIrreducibleInductionFiniteLengthReduction.{u, uV}
    RationalPointFamily.rationalSupercuspidalInductionFiniteLength.{u, max (u + 1) uV}

end Langlands.Aubert.General
