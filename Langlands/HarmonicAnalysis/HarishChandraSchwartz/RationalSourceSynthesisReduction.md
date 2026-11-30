# Reduction of the rank induction and of the degree-zero operator to the source wave-packet inputs

This module states that four results of Waldspurger (2003) about wave
packets, taken at the normalization of the source, suffice in every relative
semisimple rank for Théorème VIII.1.2, for the vanishing case of the
inversion formula of VIII.1, and for the operator
\(f \mapsto {}^{\circ}f\) of VIII.2. It states the reduction and does not
prove it.

Both declarations are in the namespace `Langlands.HarishChandraSchwartz`.

## The degree-zero operator at a special-vertex compact

`RationalSourceDegreeZeroOperatorExistenceStatement` quantifies over a
nonarchimedean local field `F` of any characteristic, an affine connected
reductive group scheme `G` locally of finite type over `F`, a maximal split
torus `i : S ⟶ G`, a generic cocharacter `ν`, and

- an open subgroup `K` of `G(F)` that is compact, satisfies the Iwasawa
  decomposition with the minimal parabolic `standardParabolicPoints i ν ∅`,
  and has `WeakExpansion.IsSpecialVertexCompact ν hi K`: it is the compact
  subgroup of a special vertex of an apartment of the torus (Waldspurger
  I.1, printed p. 240);
- a matrix representation `ρ` of `G` that is a closed immersion, with
  `K ≤ rationalHeightSubgroup ρ`: the elements of `K` have matrix norm at
  most one.

It asserts that there is a complex-linear operator `P` on the Schwartz space
`RationalSchwartzSpace hK hPK ρ` with
`IsRationalDegreeZeroOperator hK hPK ρ (RationalDynamicSource.ambientHaar K hK) P`,
where the measure is the Haar measure of `G(F)` giving `K` mass one. The
predicate `IsRationalDegreeZeroOperator` is the conjunction of six laws: the
range of `P` lies in the cuspidal Schwartz functions (Lemma VIII.2.1); `P`
commutes with left and right translations (used in the proof of Proposition
VIII.4.1); `P` commutes with complex conjugation, with
\(f \mapsto \check f\) and with the twists by unitary unramified characters
(Remark VIII.2.2); and the left convolution identity of Lemma VIII.2.3 holds
for the given Haar measure.

The Library has another existence statement with a different scope.
`RationalDegreeZeroOperatorExistenceStatement` ranges over every compact open
subgroup with the Iwasawa decomposition and every closed matrix
representation, and asserts that there are some Haar measure and an operator
with the six laws for it. The statement here takes a compact with
`IsSpecialVertexCompact` and a closed matrix representation integral on it,
and asserts the existence of an operator for one prescribed measure, the
Haar measure giving `K` mass one. The data here are those of the source,
which fixes a special
maximal compact subgroup `K` (I.1, printed p. 240) and an algebraic embedding
`τ : G → GL_n(F)` with `τ(K) ⊂ GL_n(O)` (I.1, printed p. 242), and normalizes
the Haar measure by `K`.

## The reduction

`RationalSourceSynthesisReductionStatement` is the implication

```
RationalSourceSynthesisInputsStatement →
  (∀ n, RationalStrictlyLowerRankOrbitFinitenessStatement n ∧
        RationalStrictlyLowerRankSourceFourierInjectivityStatement n) ∧
  RationalSourceDegreeZeroOperatorExistenceStatement
```

Its hypothesis, defined in the module `RationalSourceSynthesisInputs`, is the
conjunction of the continuity of the wave-packet map of Proposition VI.3.1,
the integrability coming from Lemma VI.2.2, the inverse identity of Theorem
VII.2.5 and the orbit comparisons of Remark VIII.2.2, each at one
special-vertex compact, the Haar measures normalized by it, and compact
pictures and density data that use it.

Its first conclusion says that, for every `n`, on every connected reductive
group of relative semisimple rank less than `n`:

- for every split component, every Haar measure on the quotient by it and
  every compact open subgroup `H`, the orbits of discrete series with
  nonzero `H`-fixed vectors under the unitary unramified characters are
  finite in number, in the form
  `RationalLocalDiscreteSeriesOrbitFinitenessStatement` (Théorème VIII.1.2);
- `RationalLocalSourceFourierInjectivityStatement` holds: for every
  special-vertex compact `K` with the Iwasawa decomposition, every closed
  matrix representation `ρ`, split components of the chosen Levi models with
  the quotient measures equal to `sourceQuotientHaar` for `K`, and compact
  data all with compact `K`, and under the two analytic premises that the
  predicate keeps, a Schwartz function whose Fourier family
  `rationalSemistandardFourierFamily` vanishes is zero. The two premises are
  `SquareIntegrableWeight` for the Haar measure giving `K` mass one, the
  function `Ξ` of `K` and the height of `ρ`, and `HasTemperedCoefficients`,
  for that `Ξ` and height, of the normalized induction of every irreducible
  admissible representation of a Levi subgroup that is square integrable
  modulo its split center. They are needed to define the Fourier family.
  This is the case of a vanishing Fourier family in the inversion formula
  VIII.1 (2); it is not the full formula.

Its second conclusion is the existence statement of the previous section,
for groups of every rank.

The field universe `u` and the universe `uV` of the carriers of the
representations are independent; the existence statement involves only `u`.

## Origin

The source proves Théorème VIII.1.1, the surjectivity of the wave-packet
map \(\kappa\), which it shows equivalent to a finiteness assertion (1) and
the inversion formula (2), together with Théorème VIII.1.2, by induction on
the semisimple rank (VIII.1, printed pp. 320–321). At a given rank it sets
\({}^{\circ}f = f - \kappa(\psi)\), where \(\psi\) is the part of the
Fourier family of \(f\) on the proper parabolic subgroups (VIII.2, printed
p. 321). Lemma VIII.2.1 (printed pp. 321–322) identifies the functions
\({}^{\circ}f\) with the Schwartz functions whose constant terms along all
proper semistandard parabolic subgroups vanish; its proof uses Theorem
VII.2.5 and the formula (2) for the proper Levi subgroups. Remark VIII.2.2
and Lemma VIII.2.3 (printed p. 322) give the symmetries of
\(f \mapsto {}^{\circ}f\) and the convolution identity, and Proposition
VIII.4.1 (printed pp. 327–328) deduces that the projected cuspidal levels are
finite dimensional. VIII.5 (printed pp. 331–332) then proves Théorème
VIII.1.2 and Théorème VIII.1.1 at that rank.

The wave packets enter this argument through the four results of the
hypothesis: VI.3.1 places \(\kappa(\psi)\) in the Schwartz space, VII.2.5
computes its Fourier family, VIII.2.2 compares the orbits under the three
symmetries, and VI.2.2 gives the absolute convergence used to compute the
convolution of a cuspidal function with a wave packet. The statement of this
module says that these four suffice for the conclusions above.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333,
[DOI](https://doi.org/10.1017/S1474748003000082), registered as
`waldspurger-2003-plancherel`. Printed page = PDF page + 234.

- I.1, printed p. 240: the special maximal compact subgroup and the Haar
  measures normalized by it.
- I.1, printed p. 242: the algebraic embedding into `GL_n` that is integral
  on the compact, and the height.
- Théorème VII.2.5, printed p. 320.
- VIII.1, Théorème VIII.1.1 and Théorème VIII.1.2, printed pp. 320–321: the
  statements and the induction on the semisimple rank.
- VIII.2, Lemme VIII.2.1, Remarque VIII.2.2 and Lemme VIII.2.3, printed
  pp. 321–322.
- Proposition VIII.4.1, printed pp. 327–328.
- VIII.5, printed pp. 331–332.
