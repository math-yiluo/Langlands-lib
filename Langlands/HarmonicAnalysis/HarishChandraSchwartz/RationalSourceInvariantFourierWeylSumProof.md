# Proposition VII.2.1 for invariant families at the source compact

Proposition VII.2.1 of Waldspurger, *La formule de Plancherel pour les groupes
p-adiques (d'après Harish-Chandra)*, DOI 10.1017/S1474748003000082 (printed
pp. 317–318), computes the Fourier transform of the wave packet of a smooth
family. Its proof combines three results: the constant-term formula VI.4.1(ii)
(printed p. 306), the evaluation VII.1.2 of the Fourier transform through the
constant term (printed p. 315), and Fourier inversion on the Levi `M` with
`M = G`. This module carries out that combination for the components of the
families of `rationalSemistandardThetaInvariantSections` (the invariant
families of VI.3) at the source compact `K`. The formula VI.4.1(ii)
(`CommonLeviConstantTermStatement`) is first a hypothesis: from it the file
derives `RationalSourceInvariantFourierWeylSumStatement`
(`rationalSourceInvariantFourierWeylSumStatement_of_commonLeviConstantTerm`).
The final theorem `Langlands.HarishChandraSchwartz.rationalSourceInvariantFourierWeylSum`
discharges the hypothesis with the Library theorem `commonLeviConstantTerm`
(module `RationalSemistandardWavePacketConstantTermProof`) and proves
`RationalSourceInvariantFourierWeylSumStatement`. Registered
source: `waldspurger-2003-plancherel`, SHA256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.

All declarations except the final theorem are in the namespace
`Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing`. Fix
the comparison data `C : WeylSectionComparisonData a ha mu d hG`. Write
`Theta` for the full indices `t = (P, O_t)`: a semistandard spectral index
together with an orbit class of its Levi.

## The normalization of the comparisons

`leviNormalizationMatches_of_intrinsic`: if the quotient Haar measures `mu`
have the intrinsic source normalization
(`SourceMeasure.IntrinsicQuotientNormalization`), then for every index `t` the
normalization `C.normalization t` of the Weyl comparison has the split centre
and quotient measure of `t` (`LeviNormalizationMatches`). The two components
are `SourceMeasure.comparisonCenter_map` and
`SourceMeasure.comparisonQuotientHaar_map`. This is a hypothesis of
`CommonLeviConstantTermStatement`.

## Counting Weyl classes

Fix `t` and a compact Weyl lift `n : C.Lift t t.1` from `t` to its own
parabolic.

- `targetOrbit C t q n` is the orbit class `(C.target t q n).2` at the Levi of
  `q`, and `target_eq_mk_targetOrbit` records `C.target t q n = (q,
  targetOrbit C t q n)` (by definition).
- `target_eq_iff_quotientWeylTransports`: `C.target t t.1 n = (t.1, O)` if and
  only if the class of `n` in `W(G|M)` (`liftClass`), viewed as a Weyl
  transporter, carries the orbit of `t` to `O` (`quotientWeylTransports`). One
  direction is `C.target_transports`. The other is
  `WeylTransports.eq_of_same_parabolic`: two orbits of the same Levi
  reached by the same Weyl element are equal.
- `sum_ite_targetOrbit_eq_orbitWeylSum`: let `lift` choose a compact lift of
  every class `w ∈ W(G|M)`, with `liftClass (lift w) = w`. Then, for every
  element `x` of an additive commutative monoid,

  `∑_{w ∈ W(G|M)} (if targetOrbit (lift w) = O then x else 0) =
    orbitWeylSum a ha mu t (t.1, O) (C.centralizer_le t.1) (fun _ => x)`.

  Both sides are `x` times the number of classes that carry `O_t` to `O`: the
  left side by `Finset.sum_ite`, the right side by definition of
  `orbitWeylSum`. The two index sets are matched by the previous equivalence
  (`Equiv.subtypeEquivRight`).
- `orbitWeylSum_const`: a Weyl orbit sum of a constant `x` is
  `Nat.card (OrbitWeylTransporters ..) • x`.

## Auxiliary lemmas on coefficient vectors and components

- `productInducedCoefficientObject_ext`: two vectors of
  `productInducedCoefficientObject` with the same value
  (`semistandardCoefficientEval`) at every pair of points of `G(F)` are equal.
- `semistandardCoefficientEval_smul`, `semistandardCoefficientEval_nsmul`:
  evaluation commutes with complex and natural multiples.
- `componentAt f p O` is the value of a smooth family `f` at the index
  `(p, O)`, as an element of `smoothOrbitSections` of the orbit `O` of the
  Levi of `p`; `componentAt_val` records its value. It is the component
  `rationalSemistandardThetaComponent` at `(p, O)`, with its type written for
  the pair `(p, O)` directly. The main theorem applies the Levi read-off to
  the family `O ↦ componentAt ψ p O`.

## The comparison integrals of an invariant family

`integral_constantTermWeylOrbit_eq_targetOrbit`: for `ψ` an invariant family,
a compact Weyl lift `n` from `t` to its own parabolic, `g ∈ G(F) × G(F)` and
`m ∈ M(F)`, the integral over the orbit of `t` (`componentOrbitMeasure`) of the
comparison terms `constantTermWeylOrbit C n` of the component of `ψ` at `t`
equals the integral over the target orbit `O_n = targetOrbit C t t.1 n`
(`SourceMeasure.normalizedOrbitMeasure` of its base class) of the Levi
coefficients `unitaryOrbitLeviCoefficient` of the component of `ψ` at
`(P, O_n)`. This is the second part of `integral_constantTermWeylOrbit_eq`
(module `RationalSemistandardInvariantConstantTerm`), applied to the components
of `ψ` at `t` and at `C.target t t.1 n`; the invariance of `ψ` gives its
hypothesis.

## The main theorem

`fourierFamily_schwartzPacket_eq_orbitWeylSum`. Assume the hypotheses of
`RationalSourceInvariantFourierWeylSumStatement` (module
`RationalSourceWavePacketFourier`) that this proof uses: `K` is a compact open
special-vertex compact (`IsSpecialVertexCompact`) forming an Iwasawa pair with
the minimal parabolic, `d p` has compact `K` and `mu p` is the source quotient
Haar measure for every `p`, the packet data `Q` have compact `K`, and the
Schwartz membership, square-integrability, modular and temperedness data are
given. Assume in addition:

- `h41 : CommonLeviConstantTermStatement C hindex Q hK hPK ρ hi`, the formula
  VI.4.1(ii);
- `hmass`: every element of the split centre `A_M` of a Levi `M` lying in the
  common kernel `M¹` of its norm characters lies in `K`.

Then for every invariant family `ψ`, every index `t = (P, O_t)` with Levi `M`
and every orbit `O` of `M`, the Fourier family
(`rationalSemistandardFourierFamily`) of the Schwartz packet of the component
of `ψ` at `t`, read at `(P, O)`, is

`γ(G|M) c(G|M)² · ∑_{s ∈ W(G|M), s O_t = O} ψ(P, O)`,

written in Lean as `sourceWeylScale hG C.presentation hK t.1 •
orbitWeylSum a ha mu t (t.1, O) (C.centralizer_le t.1) (fun _ => ψ(t.1, O))`.
This is the conclusion of `RationalSourceInvariantFourierWeylSumStatement`.

### Proof

1. *Normalizations.* The special-vertex hypothesis gives the special compact
   properties of `K`. The hypotheses on `d` and `mu` give the intrinsic
   quotient normalization (`sourceQuotientHaar_normalized`) and the source
   Levi quotient Haar property, hence the source compact compatibility and,
   by `leviNormalizationMatches_of_intrinsic`, the normalization hypothesis of
   VI.4.1(ii) at `t`. Choose compact lifts `lift w` of all classes
   `w ∈ W(G|M)` (`liftClass_surjective`). Then `h41` gives, at every pair
   `x ∈ G(F) × G(F)` and every `y ∈ M(F)`: the comparison terms are integrable
   on the orbit of `t`, and the induced constant term of the packet at `(x, y)`
   is `γ(G|M) c(G|M)²` times the sum over `w` of their integrals.
2. *Measures on the Levi.* `fourierAnalyticAt` (VII.1.2 inputs on the Levi of
   `t` at the orbit `O`) gives the Harish-Chandra space data of `M`. On the
   split centre, take `splitCenterSourceHaar` (module
   `RationalSemistandardSplitCenterSourceHaar`): `exists_isCompatible_splitCenterSourceHaar`
   gives a compatible quotient measure carried to `mu t.1`, and
   `splitCenterSourceHaar_normKernel` with `hmass` gives `μ_A(A_M ∩ M¹) = 1`.
3. *Evaluation.* Both sides are functions of the representative `A` of `O`
   with values in coefficient vectors. By `productInducedCoefficientObject_ext`
   it suffices to compare their values at every pair `x`. By
   `rationalSemistandardFourierOrbit_eval_constantTerm` (VII.1.2), the left
   side at `x` is the Fourier transform at `A` of the constant term of the
   packet at `x`.
4. *Read-off on the Levi.* Apply `SourceMeasure.coefficientFourierTransform_leviOrbitSum`
   (module `RationalSemistandardLeviWavePacketFourier`) to the family
   `O' ↦ componentAt ψ t.1 O'`, the finite set `W(G|M)`, the orbit classes
   `w ↦ targetOrbit C t t.1 (lift w)` and `γ = γ(G|M) c(G|M)²`. Its hypothesis
   on the constant term is step 1, with each orbit integral rewritten by
   `integral_finsetSum` and `integral_constantTermWeylOrbit_eq_targetOrbit`.
   The conclusion is that the Fourier transform at `A` is
   `μ_A(A_M ∩ M¹) γ ∑_{w} (if targetOrbit (lift w) = O then ψ(t.1, O)(A)(x) else 0)`.
5. *Counting.* With `μ_A(A_M ∩ M¹) = 1`, `sum_ite_targetOrbit_eq_orbitWeylSum`
   and `orbitWeylSum_const` on both sides turn this into the value at `A` and
   `x` of the right side.

## The source compact and the closed statement

`fourierFamily_schwartzPacket_eq_orbitWeylSum_of_isSourceCompactAt` replaces
`hmass` by the hypothesis `IsSourceCompactAt i K.toSubgroup` of
`RationalSourceInvariantFourierWeylSumStatement`. Its other hypotheses are
`h41` and the hypotheses of that statement, and its conclusion is the same.
The proof applies `fourierFamily_schwartzPacket_eq_orbitWeylSum` and gives
`hmass` by `SourceMeasure.mem_sourceCompact_of_mem_splitCenter` (module
`RationalSemistandardSplitCenterSourceCompact`) at the Levi model
`chosenLeviModel p` and its split component `a p`.

`rationalSourceInvariantFourierWeylSumStatement_of_commonLeviConstantTerm`.
Assume `CommonLeviConstantTermStatement C hindex Q hK hPK ρ hi` for every
nonarchimedean local field `F`, every connected reductive `G`, every maximal
split torus `i`, every compact open `K` forming an Iwasawa pair with the
minimal parabolic of a cocharacter `ν`, every matrix representation `ρ`, and
all data `T, a, ha, mu, d, hindex, C, Q` with the instances of that statement.
Then `RationalSourceInvariantFourierWeylSumStatement` holds. The proof
introduces the binders of the statement and applies the previous theorem,
with `h41` the hypothesis at these data.

## The final theorem

`Langlands.HarishChandraSchwartz.rationalSourceInvariantFourierWeylSum` states
`RationalSourceInvariantFourierWeylSumStatement` (Proposition VII.2.1 at the
source compact, for the components of an invariant family). Its proof applies
`rationalSourceInvariantFourierWeylSumStatement_of_commonLeviConstantTerm`.
For the hypothesis it introduces the data `F, G, hG, S, i, hi, ν, K, hK, hPK,
N, ρ, T, a, ha, mu, d, hindex, C, Q` with their instances and applies
`commonLeviConstantTerm C hindex Q hK hPK ρ hi`, which proves
`CommonLeviConstantTermStatement C hindex Q hK hPK ρ hi` for these arbitrary data.
