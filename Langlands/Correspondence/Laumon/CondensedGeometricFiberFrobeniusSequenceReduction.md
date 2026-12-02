# The Frobenius sequence of constructible sheaves from its three inputs

Module `Langlands.Correspondence.Laumon.CondensedGeometricFiberFrobeniusSequenceReduction`,
namespace `Langlands.Henniart.Laumon`. This module proves that
`CondensedGeometricFiberFrobeniusSequenceStatement` is equivalent to the conjunction
`CondensedGeometricFiberFrobeniusSequenceInputStatement` of two inputs: locally finitely presented
module objects, and extension by zero. The inputs are stated in
`Langlands.Correspondence.Laumon.CondensedGeometricFiberFrobeniusSequenceInputs`, whose Markdown
fixes the notation. The third input of that module, closed pushforward, is used through its proof
`condensedFrobeniusSequenceClosedPushforward`
(`Langlands.Correspondence.Laumon.CondensedFrobeniusSequenceClosedPushforwardProof`). This
module does not prove the other two.

Throughout, \(k\) is a finite field, \(\ell \ne \operatorname{char} k\) a prime,
\(\Lambda = \) `Profinite.padicAlgClRingObj ℓ`, and `X` an object of `Over (Spec k)` whose
structure morphism is locally of finite type, quasi-compact and separated. The scheme `X.left`
is then locally noetherian (`LocallyOfFiniteType.isLocallyNoetherian`) and quasi-compact, hence
noetherian, and its underlying space is noetherian.

## Results

- `condensedFrobeniusSequence_lowerShriek_lowerStar_upperStar`. Assume the three inputs. Let
  \(j : W \to X\) be an open inclusion, \(\kappa : Z \to W\) a closed immersion, and \(M\) a
  module object over \(\Lambda_X\) such that \((j \circ \kappa)^* M\) is pro-étale locally
  finitely presented. Then `condensedFrobeniusSequence ℓ X.hom` holds at
  \(j_!\, \kappa_*\, (j \circ \kappa)^* M\).

  *Proof.* With \(t\) the structure morphism `X.hom`, the composites \(t \circ j \circ \kappa\)
  and \(t \circ j\) are locally of finite type, quasi-compact and separated. The open
  inclusion \(j\) is quasi-compact because `X.left` is noetherian.

  1. The locally-finitely-presented input, applied to `Over.mk (κ ≫ W.ι ≫ X.hom)`, gives the
     property at \((j \circ \kappa)^* M\).
  2. This sheaf is constructible (weil-conjectures'
     `isConstructibleModuleObject_of_isLocallyFinitelyPresented`). The closed-pushforward
     input, applied to `Over.mk (W.ι ≫ X.hom)` and \(\kappa\), gives the property at
     \(\kappa_* (j \circ \kappa)^* M\).
  3. That sheaf is constructible (weil-conjectures'
     `isConstructibleModuleObject_lowerStar_of_isClosedImmersion`, since \(W\) is noetherian).
     The open-extension input then gives the property at its extension by zero along \(W\).
- `condensedFrobeniusSequence_of_isConstructibleModuleObject`. Assume the three inputs. Every
  constructible module object \(M\) over \(\Lambda_X\) satisfies
  `condensedFrobeniusSequence ℓ X.hom`.

  *Proof.* Constructibility gives a stratification \(S\) of `X.left` with \(M\) locally finitely
  presented on each stratum, after pullback along the stratum's immersion. The property
  `condensedFrobeniusSequence ℓ X.hom` contains the zero objects and is closed under
  isomorphisms and extensions: these are instances of `IsoAlgebra.frobeniusSequence`. So
  `Langlands.CondensedDevissage.prop_of_stratification_lowerStar` reduces the claim to the
  sheaves \(j_!\, \kappa_*\, (j \circ \kappa)^* M\), where \(j : W \to X\) is the open
  inclusion and the image of \(j \circ \kappa\) lies in a stratum \(S_a\). There \((j \circ \kappa)^* M\) is
  locally finitely presented. This follows from the local finite presentation of the pullback
  of \(M\) along the immersion of \(S_a\), by weil-conjectures'
  `localFinitePresentation_upperStar_of_range_subset` and `isLocallyFinitelyPresented_mapMod_iff`.
  Conclude by the previous result.
- `condensedGeometricFiberFrobeniusSequence_of_inputs`: `CondensedGeometricFiberFrobeniusSequenceInputStatement`
  implies `CondensedGeometricFiberFrobeniusSequenceStatement`. This is the previous result, with
  the closed-pushforward input supplied by `condensedFrobeniusSequenceClosedPushforward`. It is
  translated into the three items of the statement by `frobeniusSequence_geometricFiberProj_iff`.
- `condensedGeometricFiberFrobeniusSequenceInputs_of_statement`: conversely,
  `CondensedGeometricFiberFrobeniusSequenceStatement` implies both inputs. Each conclusion is the
  statement applied to a constructible module object, translated by
  `frobeniusSequence_geometricFiberProj_iff`:
  - a locally finitely presented module object is constructible
    (`isConstructibleModuleObject_of_isLocallyFinitelyPresented`);
  - the extension by zero along \(U.\iota\) of a constructible module object is constructible
    (weil-conjectures' `isConstructibleModuleObject_openImmersionLowerShriek`; \(U.\iota\) is
    quasi-compact because `X.left` is noetherian).

  The hypothesis that the property holds on \(U\) is not used.
- `condensedGeometricFiberFrobeniusSequenceInputs_iff`: `CondensedGeometricFiberFrobeniusSequenceInputStatement`
  is equivalent to `CondensedGeometricFiberFrobeniusSequenceStatement`.

## Lean form

The module removes the instances `CategoryTheory.sfbRegularAbMonoidal` and
`WeilConjectures.CompletedCoefficientPushforward.hasDerived` from instance search, like the
module of the statement. The translation between `condensedFrobeniusSequence` and the items of
the statement always instantiates `frobeniusSequence_geometricFiberProj_iff`, which is stated for
an arbitrary commutative condensed ring. A direct definitional match at
\(\Lambda = \) `Profinite.padicAlgClRingObj ℓ` exceeds the kernel's default limit.

## Provenance

The dévissage of a constructible sheaf into extensions by zero of closed pushforwards of
locally finitely presented sheaves on strata is the standard reduction for constructible
sheaves along a stratification. See the Markdown of
`Langlands.AlgebraicGeometry.CondensedOpenClosedDevissage`. Beilinson, Bernstein and Deligne,
*Faisceaux pervers*, (5.1.2.3)–(5.1.2.4), compute global continuous Galois cohomology on the
cohomology groups of the geometric fibre by Frobenius invariants and coinvariants. This
motivates the local sequence of sheaves, whose difference map acts on \(p_*p^*M\) and whose
acyclicity condition concerns \(p^*M\) for \(p_*\). See the Markdown of
`Langlands.Correspondence.Laumon.CondensedGeometricFiberFrobeniusSequenceInputs`.

The declarations of weil-conjectures used here are those of commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`.
