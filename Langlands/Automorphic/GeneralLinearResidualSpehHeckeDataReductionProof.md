# Proof of the reduction of the Speh Hecke data to the local constituents

The module `Langlands.Automorphic.GeneralLinearResidualSpehHeckeDataReductionProof` proves
`Langlands.Automorphic.DiscreteHeckeIsolation.GeneralLinearResidualSpehHeckeDataReductionStatement.{uV}`
as the theorem `generalLinearResidualSpehHeckeDataReduction`. Assuming
`GeneralLinearL2SphericalHeckeCharacterStatement` (the spherical Hecke character of an
irreducible summand of `L²([GL_{r+1}])`) and `GeneralLinearResidualSpehConstituentStatement.{uV}`
(the local constituents of the residual spectrum at the unramified places), it derives
`GeneralLinearResidualSpehHeckeDataStatement.{uV}`. The carrier universe `uV` is the same
throughout and is left free.

## The local lemma

`standardHeckeElement_eq_of_intertwining` is a statement about one finite place `p`. Its data are:

- a representation `σ` of `GL_{r+1}(F_p)` and a subspace `W` of its space;
- a character `χ` of the spherical Hecke algebra with `HasSphericalHeckeCharacterOn σ W χ`;
- an object `A` of the correspondence category `AutomorphicObject (padicField p) r.succPNat`
  with spherical Hecke spectrum `t`, in the sense of `HasSphericalHeckeSpectrum`;
- an injective intertwining map `f : A → σ` with values in `W`.

It concludes that `χ` takes the value `standardHeckeScalar (padicField p) t i` on every standard
Hecke element `standardHeckeElement (padicField p) r i`.

The proof proceeds as follows.

1. `HasSphericalHeckeSpectrum` gives a nonzero `GL_{r+1}(𝒪_p)`-fixed vector `a` of `A`, on which
   each standard Hecke operator acts by its standard scalar.
2. `A` is smooth, so `f` lifts to an intertwining map `T = smoothLift A.obj.isSmooth f` into
   the smooth part of `σ`. Its image `y` of `a` on fixed vectors is nonzero because `f` is
   injective, and it lies in `W`.
3. `Hecke.cornerAction_intertwiner` says that the corner action commutes with `T`, for the
   Haar measure `sphericalHaar` and the compact open subgroup `sphericalOpenSubgroup`. The
   left side is `smoothSphericalHeckeAction σ` and the right side is
   `standardHeckeOperator (padicField p) A`. So the standard Hecke element sends `y` to
   `standardHeckeScalar t i • y`.
4. By hypothesis it also sends `y` to `χ (standardHeckeElement …) • y`. Since `y ≠ 0`, the
   two scalars are equal (`smul_left_injective`).

## The main proof

Let `P` be an irreducible summand of canonical `L²([GL_{r+1}])` that is not contained in the
full almost-everywhere cuspidal subspace. The constituent hypothesis gives the following data:

- `m`, `d` and `hmd : ∑ j : Fin m, (d + 1) = r + 1`;
- a cuspidal realization `S` trivial on the positive split centre;
- a presentation `Q` with irreducible admissible finite local components (`h`);
- `1 < m`;
- a finite set `E` of finite places with the local constituent property outside `E`.

Write `χ j = spehBlockCharacter F m j`. The exceptional set is enlarged to

`U = Q.exceptional ∪ E ∪ ⋃_j (χ j).finiteHeckeDeterminantTail (d + 1)`,

and the presentation of the conclusion is `Q.restrict hU`. The identity `m (d + 1) = r + 1`
follows from `hmd` by `Finset.sum_const`. Triviality on the split centre and `1 < m` are passed
on unchanged.

Fix a finite place `p ∉ U`. Then `p` is outside `E` and outside the exceptional set of each twist
`Q.heckeDeterminantTwist (χ j)`, which is
`Q.exceptional ∪ (χ j).finiteHeckeDeterminantTail (d + 1)` by
`CuspidalSpectralPresentation.heckeDeterminantTwist_exceptional`.

1. **The blocks are spherical.** Let `s j` be the spectrum of the twist by `χ j` at `p`, a
   multiset of `d + 1` nonzero complex numbers. The twist has this spectrum (`hasSpectrum`).
   `LocalRealization.hasSphericalHeckeSpectrumClass_iff` and
   `Unramified.hasSphericalHeckeSpectrumClass_classOf` transfer it to the local component as an
   object of the correspondence category, with the Hecke-operator form of the spectrum.
   `sphericalHeckeComparison` turns this into `HasSphericalSpectrum`.
2. **The subquotient is spherical with the sum spectrum.** The constituent hypothesis at `p`
   gives `A` with a nonzero spherical vector, `A` a subquotient of the normalized induced
   representation from the local components of the twists, and an injective intertwining map
   `f` from `A` into the restriction of `L²` to `GL_{r+1}(F_p)` with values in `P`.
   `ProductInducedSpectrum.exists_hasSphericalSpectrum_of_isSubquotientOf_productInduced` gives
   `t` with `HasSphericalSpectrum (padicField p) A t` and `t = ∑_j s j` as multisets.
   `sphericalHeckeComparison` turns this back into `HasSphericalHeckeSpectrum`.
3. **The character of `P`.** The image under `f` of a nonzero spherical vector of `A` is a
   nonzero `GL_{r+1}(𝒪_p)`-fixed vector of `P`. The fixed-vector map `fixedVectorsMap` shows
   that it is fixed. The spherical character hypothesis then gives `χP` with
   `HasSphericalHeckeCharacterOn (canonicalL2LocalAction F r p) P χP`.
4. **Conclusion.** The witness multiset is `t`. Its equality with
   `∑ j, Eigenvalues.scale ((χ j).finiteUniformizerValue p) (spectrum of Q at p)` is `t = ∑ s j`
   followed by `rfl`. The spectral system of the twist is by definition the scaled spectral system
   of `Q` (restricted), and the spectrum of `Q.restrict hU` at `p` is the spectrum of `Q` there.
   The values of `χP` on the standard Hecke elements come from the local lemma, applied with
   `σ = canonicalL2LocalAction F r p`, `W = P`, `A`, `t` and `f`.

## Mathematical origin

The multiset identity of the conclusion is the numerical content of the unramified Euler factor of
a Speh representation in Getz–Hahn, *An Introduction to Automorphic Representations*, §10.8,
printed p. 290 (PDF p. 302), in the unnumbered display immediately before Theorem 10.8.1:
`L(s, (σ, m)_v) = ∏_{i=1}^m L(s - i + (m + 1)/2, σ_v)` at a finite place `v` where `σ` is
unramified. In the proof, the Satake multiset of the spherical constituent `A` of the induced
representation is the sum of the Satake multisets of the twisted blocks. The embedding `f` of `A`
into the local restriction of `P` then transports the standard Hecke scalars of `A` to the
character `χP` by which the spherical Hecke algebra acts on the spherical fixed vectors of that
local restriction (step 3 and the local lemma). No isomorphism of local factors of `P` is
constructed or used. As background, Getz–Hahn Proposition 7.1.2, printed p. 184 (PDF p. 197),
shows that the Hecke character determines an irreducible spherical representation up to
isomorphism. The block exponents `(m + 1)/2 - (j + 1)` are those of the point
`((m - 1)/2, …, (1 - m)/2)` of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)* (1989),
Introduction and Théorème, pp. 605–606. The analytic input of that theorem, residues of
Eisenstein series, enters only through the hypothesis
`GeneralLinearResidualSpehConstituentStatement`.

The proof uses only the Library declarations named above and Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).
