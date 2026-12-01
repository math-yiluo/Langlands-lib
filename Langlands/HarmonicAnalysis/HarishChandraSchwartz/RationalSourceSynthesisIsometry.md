# The isometry of the synthesis at the source compact

This module states the first assertion of Théorème VII.2.5 of Waldspurger
(2003), that the wave-packet map \(\kappa\) is an isometry of
\(C^\infty(\Theta)_{\mathrm{inv}}\) onto its image, for the Library's actual
synthesis at the normalization of the source, and the implication that
derives it from the second assertion of the same theorem, the inverse
identity, at the same data. It states both and proves neither.

## Names

Both declarations of the module are in the namespace
`Langlands.HarishChandraSchwartz`. The other names on this page are in the
following namespaces.

- `Langlands.HarishChandraSchwartz.RationalSemistandard`: the names with the
  prefixes `SynthesisIsometry.`, `SynthesisInverse.`, `GlobalSynthesis.`,
  `GlobalForm.` and `WavePacketPairing.`, and `chosenLeviModel`,
  `CompactData`, `WeylSectionComparisonData`, `ModularNormalization`,
  `temperedInductionAt` and `rationalSemistandardDensitySign`.
- `Langlands.HarishChandraSchwartz`: `WeakExpansion.IsSpecialVertexCompact`,
  `RationalSourceSynthesisInverseStatement`,
  `rationalSemistandardThetaInvariantSections`,
  `rationalSemistandardModularNormalization`, `rationalXi`,
  `RationalSchwartzSpace`, `SquareIntegrableWeight` and
  `HasTemperedCoefficients`; `HarishChandraSchwartz.pairing` is
  `Langlands.HarishChandraSchwartz.pairing`.
- `Langlands.Plancherel`: `RationalDynamicSource.ambientHaar` and
  `WaldspurgerSourceNormalization.IsSourceCompactAt`.
- `Langlands.BruhatTits.SpecialCompact`: `SpecialCompactProperties`.
- `Langlands.GroupScheme`: `standardParabolicPoints` and
  `SemistandardSpectralFiberFinitenessStatement`.

## The isometry statement

`RationalSourceSynthesisIsometryStatement` quantifies over a nonarchimedean
local field `F` of any characteristic, an affine connected reductive group
scheme `G` locally of finite type over `F`, a maximal split torus
`i : S ⟶ G`, a generic cocharacter `ν`, and

- an open subgroup `K` of `G(F)` that is compact, satisfies the Iwasawa
  decomposition with the minimal parabolic `standardParabolicPoints i ν ∅`,
  and has `WeakExpansion.IsSpecialVertexCompact ν hi K`: it is the compact
  subgroup of a special vertex of an apartment of the torus (Waldspurger
  I.1, printed p. 240);
- a matrix representation `ρ` of `G` that is a closed immersion, which gives
  the height of the Schwartz space `RationalSchwartzSpace hK hPK ρ`;
- for every semistandard index `p`, a split component `a p` of the chosen
  Levi model, with the instances that its split center and the image of the
  rational points of `a p` are normal subgroups, and a measurable and Borel
  structure on the quotient of the Levi by the split center;
- a measure `mu p` on that quotient that is a Haar measure, invariant under
  inversion, and equal to
  `(chosenLeviModel p).sourceQuotientHaar (a p) K hK`, the Haar measure
  giving the image of `K ∩ M` mass one;
- compact data `d p` with `(d p).compact = K`;
- the finiteness `hindex` of the index of the valuation image of every `a p`;
- a Weyl section comparison `C : WeylSectionComparisonData a ha mu d hG`,
  which defines the invariant families \(C^\infty(\Theta)_{\mathrm{inv}}\),
  and density data `Q t` for the presentations `C.presentation` with
  `(Q t).compact = K`.

These are exactly the data of `RationalSourceSynthesisInverseStatement` in the
module `RationalSourceSynthesisInputs`, in the same order.

It concludes
`SynthesisIsometry.SynthesisIsometryStatement hG a ha mu d hindex C Q hK hPK ρ`.
That proposition keeps its own premises, in this order: maximality of the
torus, `SemistandardSpectralFiberFinitenessStatement`, genericity of `ν`, the
special compact properties `SpecialCompactProperties F i ν K`, the equalities
`(d p).compact = K` and `(Q t).compact = K`, the Schwartz membership
`GlobalSynthesis.SchwartzMembershipStatement` of the weighted synthesis,
`WaldspurgerSourceNormalization.IsSourceCompactAt i K`,
`WavePacketPairing.SourceLeviQuotientHaar a mu p` at every `p`, the `L²`
weight condition `SquareIntegrableWeight` for
`RationalDynamicSource.ambientHaar K hK`, `rationalXi hK hPK` and the height of
`ρ`, and the nonnegativity `GlobalForm.DensityNonnegative` of the density. The
first seven are the arguments of the synthesis
`GlobalSynthesis.invariantSynthesis`. Under them it asserts, for all `ψ'`, `ψ`
in `rationalSemistandardThetaInvariantSections C`,

```
HarishChandraSchwartz.pairing (RationalDynamicSource.ambientHaar K hK) (κ ψ') (κ ψ)
  = GlobalForm.invariantGlobalForm hG a ha mu d C.presentation hindex Q K hK C ψ' ψ
```

with `κ` the synthesis `GlobalSynthesis.invariantSynthesis` at these data. The
left side is the product
\((\kappa(\psi'),\kappa(\psi))_G=\int_G\overline{\kappa(\psi')(g)}\,\kappa(\psi)(g)\,dg\)
of VII.1 (printed p. 313) for the Haar measure of `G(F)` giving `K` mass one
(I.1); the right
side is the Hermitian form on \(C^\infty(\Theta)_{\mathrm{inv}}\) defined at
the end of VII.2 (printed p. 319), a weighted sum over the components of
density-weighted orbit integrals of the coefficient pairing. This is the
equality \((\kappa(\psi'),\kappa(\psi))_G=(\psi',\psi)\), the first assertion
of Théorème VII.2.5.

The closed statement fixes one compact `K` for the Schwartz weights, the Haar
measure of `G(F)`, the Levi quotient measures, the compact pictures and the
density data, as the source does in I.1. Every premise of
`SynthesisIsometryStatement` remains a premise, including those that restate
assumptions on the data such as `(d p).compact = K`; the statement asserts the
equality whenever they hold.

## The reduction

`RationalSourceSynthesisIsometryReductionStatement` is the implication

```
RationalSourceSynthesisInverseStatement → RationalSourceSynthesisIsometryStatement
```

Its hypothesis states, at the same data, the inverse identity
\(\psi_{\kappa(\psi)}[\mathcal O,P]=\psi[\mathcal O,P]\) for every invariant
family `ψ`, every full index and every inducing representative of the orbit,
in the form `SynthesisInverse.SynthesisInverseStatement`. That proposition has
premises that `SynthesisIsometryStatement` does not take: the modular
normalization `ModularNormalization p` at every semistandard index `p`,
tempered coefficients (`HasTemperedCoefficients`) of the normalized parabolic
induction of every inducing representation that is square integrable modulo
the split center, and the dense positivity `GlobalForm.DensityPositiveDense`
of the density. So the implication is not a specialization of premises. The
Library proves these three facts in its modules: the first by
`rationalSemistandardModularNormalization`, the second at a compact with the
special compact properties and a closed height by `temperedInductionAt`, and
the third, with the nonnegativity of the density, by
`rationalSemistandardDensitySign`.

The field universe `u` and the universe `uV` of the carriers of the
representations are independent.

## Origin

The source proves both assertions of Théorème VII.2.5 together, from
Propositions VII.2.1 and VII.2.2, Corollary VII.2.3 and Lemma VII.1.4
(printed p. 320). The implication of the reduction is derived from the same
source and is not stated there separately. It comes from formula (1) in the
proof of Proposition VII.2.2 (printed p. 319). The source writes it with a
second wave packet in place of \(f\), but its derivation applies to every
Schwartz function: for a smooth section \(\psi'\) of one component
\((\mathcal O',P')\) and \(f\in\mathcal C(G)\),

\[
(f_{\psi'},f)_G=\int_{\mathcal O'}\mu(\omega')\,(\psi'_{\omega'},\hat f(\omega',P'))\,d\omega',
\]

obtained by exchanging the integrals over \(G\) and over the orbit, which
converge absolutely by Lemma VI.2.2 (printed p. 298), and applying Lemma
VII.1.1 (ii) (printed p. 314). Summing over the finite support of
\(\psi'\) with the weights of \(\kappa\) and taking \(f=\kappa(\psi)\), the
inverse identity replaces \(\hat f(\omega',P')\) by \(\psi[\mathcal O',P']_{\omega'}\),
and the right side becomes \((\psi',\psi)\).

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333,
[DOI](https://doi.org/10.1017/S1474748003000082), registered as
`waldspurger-2003-plancherel`. Printed page = PDF page + 234.

- I.1, printed p. 240: the special maximal compact subgroup and the
  normalization of the Haar measures.
- Lemma VI.2.2, printed p. 298: the bound of the coefficients by `Ξ`.
- VII.1, printed p. 313: the product \((f_1,f_2)_G\).
- Lemma VII.1.1 (ii), printed p. 314.
- Proposition VII.2.2 and formula (1) of its proof, printed pp. 318–319.
- The form on \(C^\infty(\Theta)_{\mathrm{inv}}\), end of VII.2, printed
  p. 319.
- Théorème VII.2.5, printed p. 320.
