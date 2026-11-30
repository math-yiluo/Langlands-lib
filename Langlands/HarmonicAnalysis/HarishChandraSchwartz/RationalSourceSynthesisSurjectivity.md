# Surjectivity of the synthesis at the source compact from the wave-packet inputs

This module states Théorème VIII.1.1 of Waldspurger (2003), the surjectivity
of the wave-packet map \(\kappa\), for the Library's actual synthesis at the
normalization of the source, and the implication that derives it from four
results about wave packets. It states both and proves neither.

Both declarations are in the namespace `Langlands.HarishChandraSchwartz`.

## The surjectivity statement

`RationalSourceSynthesisSurjectivityStatement` quantifies over a
nonarchimedean local field `F` of any characteristic, an affine connected
reductive group scheme `G` locally of finite type over `F`, a maximal split
torus `i : S ⟶ G`, a generic cocharacter `ν`, and

- an open subgroup `K` of `G(F)` that is compact, satisfies the Iwasawa
  decomposition with the minimal parabolic `standardParabolicPoints i ν ∅`,
  and has `WeakExpansion.IsSpecialVertexCompact ν hi K`: it is the compact
  subgroup of a special vertex of an apartment of the torus (Waldspurger
  I.1, printed p. 240);
- a matrix representation `ρ` of `G` that is a closed immersion, which gives
  the height of the Schwartz space `RationalSchwartzSpace hK hPK ρ`;
- for every semistandard index `p`, a split component `a p` of the chosen
  Levi model with finite-index valuation image, and the measure `mu p` on the
  quotient of the Levi by its split center, required to equal
  `(chosenLeviModel p).sourceQuotientHaar (a p) K hK`;
- compact data `d p` with `(d p).compact = K`;
- a Weyl section comparison `C : WeylSectionComparisonData a ha mu d hG`,
  which defines the invariant families
  \(C^\infty(\Theta)^{\mathrm{inv}}\), and density data `Q t` for the
  presentations of `C` with `(Q t).compact = K`;
- the two facts that enter the construction of \(\kappa\) as arguments: the
  Schwartz membership of the synthesis
  (`GlobalSynthesis.SchwartzMembershipStatement`) and the special compact
  properties of `K`.

It concludes `FourierInversion.SynthesisSurjectivityStatement`: the map
`GlobalSynthesis.invariantSynthesis` from the invariant families to the
Schwartz space is surjective.

The Library's `FourierInversion.RationalSynthesisSurjectivityStatement` states
the same conclusion for compacts with
`WaldspurgerSourceNormalization.IsSourceCompactAt` and the special compact
properties, for heights integral on `K`, and for quotient measures giving the
image of `K ∩ M` mass one. The statement here differs in three ways. The
compact satisfies the stronger `IsSpecialVertexCompact`, which adds the
apartment axioms and bounded open stabilizers of the apartment datum; these
are used to pass to the special vertices of the Levi subgroups. The height is
any closed immersion: by `rationalCompactHeightAdaptation` such a
representation has a conjugate that is closed and integral on `K`, and by
`exists_rationalHeight_conjugate_compare` the two heights differ by a bounded
amount. The quotient measures are given by
equality with `sourceQuotientHaar`, which is the Haar measure with that
normalization.

## The reduction

`RationalSourceSynthesisSurjectivityReductionStatement` is the implication

```
RationalSourceSynthesisInputsStatement → RationalSourceSynthesisSurjectivityStatement
```

Its hypothesis, defined in the module `RationalSourceSynthesisInputs`, is the
conjunction of the continuity of the wave-packet map of Proposition VI.3.1,
the integrability coming from Lemma VI.2.2, the inverse identity of Theorem
VII.2.5 and the orbit comparisons of Remark VIII.2.2, each at one
special-vertex compact, the measures normalized by it, and compact pictures
and density data that use it.

The field universe `u` and the universe `uV` of the carriers of the
representations are independent.

## Origin

The source proves Théorème VIII.1.1 together with Théorème VIII.1.2 by
induction on the semisimple rank (VIII.1, printed pp. 320–321). By Theorem
VII.2.5, surjectivity is equivalent to the finiteness assertion (1) and the
inversion formula (2) of VIII.1. In VIII.5 (printed pp. 331–332) the source
first proves VIII.1.2, which with Remark VIII.1.3 gives (1); then, for a
Schwartz function \(f\), it sets \(\varphi = f - \kappa(\psi_f)\), observes
that the Fourier family of \(\varphi\) vanishes by Theorem VII.2.5, and
deduces \(\varphi = 0\) from Théorème VIII.4.2.

The results about wave packets used in the whole argument, including the
construction of \({}^{\circ}f\) in VIII.2 and Proposition VIII.4.1, are the
four of the hypothesis. The reduction says that they suffice for VIII.1.1 at
the normalization of the source. The source does not state this implication
separately.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333,
[DOI](https://doi.org/10.1017/S1474748003000082), registered as
`waldspurger-2003-plancherel`. Printed page = PDF page + 234.

- I.1, printed p. 240: the special maximal compact subgroup.
- VI.3, printed pp. 305–306: the map \(\kappa\) and the space
  \(C^\infty(\Theta)^{\mathrm{inv}}\).
- Théorème VII.2.5, Théorème VIII.1.1 and the assertions (1), (2), printed
  p. 320.
- Théorème VIII.1.2 and Remarque VIII.1.3, printed p. 321.
- VIII.2, printed pp. 321–322, and Proposition VIII.4.1, printed
  pp. 327–328.
- VIII.5, printed pp. 331–332.
