# Comparing ordinary geometric distributions by their class and integral formulas

`Langlands.Stabilization.MWOrdinaryComparisonStatement` gives a conditional
form of the untwisted comparison of hyperspecial choices. The two outputs
are `System.OrdinaryUnitInputs` and, under the ordinary expansion and
transfer results specified below, `System.HyperspecialStatement`.
In particular, for a common semisimple stable class \(\mathcal O\) the
second conclusion is
\[
 SA^G_{K}(V,\mathcal O)=SA^G_{K'}(V,\mathcal O).
\]
This is equality of distributions in the given test and measure coordinates.
The hypotheses concern ordinary coefficients, proper endoscopic terms,
and the geometry and measures of the integrals used in the expansion.

## Scope and origin

Let \(F\) be a number field, \(V\) a finite set of places and \(S\) a
`Descent.GeometricCoefficients.System` at \(V\). Each input includes all
archimedean places in \(V\). The specialization follows Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2
(`moeglin-waldspurger-2016-twisted-stabilization-2`), VI.5.2(1), p. 694,
and VI.5.5, p. 697. On every quasi-split inner entry assume
`Input.Ordinary`, so that the twists and \(\mathbf a\) are trivial and
the hyperspecial spaces are the subgroups themselves. Also assume
`Input.IntegralLevels` separately on every such entry. This describes the
level almost everywhere by integrality on a finite family of generators
of the affine coordinate algebra, as motivated by VI.1.1, p. 592.

The pairs compared are **all** inner entries satisfying `RelatedLevels`.
They have the same triplet and original test coordinates, and their levels
are adjoint conjugate place by place outside \(V\). Equality of the classes
and of the output distributions uses `HEq` since their types depend on
the entries. For each such pair assume a `System.PresentedPair`.

The derivation uses James Arthur, *A stable trace formula I. General
expansions* (`arthur-stable-trace-formula-I`), the remark after (8.1),
p. 105, and Proposition 10.3(b), (10.11) and its proof, pp. 137–141.
The localization and integral hypotheses below specify how to use the
ordinary expansion in this comparison. They are additional mathematical
data in this formulation.

## What is fixed at \(V\)

The two `PermittedSetting`s use the common base quasi-split global
\(K\)-group, central data and geometric tests. Their distribution bases,
ordinary solutions and levels may differ.

* For each common class, `classes` specifies a finite set of geometric
  parts \(P\), raw test maps agreeing on equal test classes and a common
  cutoff. Each side has `System.ClassLocalization` with these choices.
  Thus it supplies the labelled invariant expansions on raw tests,
  the proper-data bijection preserving weights, the individual expansions
  for the smaller children, the retention or vanishing rules on the
  supports, and the regular transfer rows with common multipliers for
  the cutoffs. This allows several stable classes within a geometric part.
  The sets and maps can depend on the class and are fixed before evaluating
  the distributions.
* For each part \(p\), `stableEntries` selects the extended basis indices
  belonging to \(\Delta\). `stableForm` sends such a label to its linear
  form on the common test space. The two ranges must coincide as **sets
  of forms**. Linear independence then gives a unique correspondence of
  these labels, independent of any enlargement or transporter.

## What is required at enlarged sets

For each part and each finite lower bound \(W_0\), `rows` gives a finite
\(W\supseteq W_0\cup V\). When the levels agree off \(W\), it requires
adjoint quotients and Borel Haar coordinates at the added finite places
and the following `Input.PositionedTables` condition.

Choose split subtori \(i_v:A_v\to G_{F_v}\) there. For any \(g_v,h_v\)
putting the two subgroups in good position relative to these subtori,
consider any adjoint transporter \(r_v\) between the **original** levels
for which
\[
 p_v(h_v)r_v p_v(g_v)^{-1}
\]
fixes \(i_v(A_v)\) on all scheme-valued points. Here \(p_v\) denotes
the adjoint quotient. In the application to a minimal Levi one uses
its defining split component, as in the good-position argument of MW
VI.2.2(5), pp. 624–625. `rows` requires the following data for this
family of transporters.

* A common unramified Levi system with two expansions, the second using
  a replacement transferred function, and a common elliptic table with
  finite Levi index set. `Fits` realizes it on both sides. This includes
  the full-group term and the proper-Levi restrictions, elliptic
  coefficients, stable functions and Weyl ratios
  \(\lvert W_0^M\rvert/\lvert W_0^G\rvert\) of (10.11).
  A map \(b\) into the second set of stable labels must give the same
  distributions as the first labels. It may be supplied separately for
  each table.
* `Input.IntegralTransport` with the two given ambient levels and \(r_v\).
  This includes the auxiliary level images and openness, class bijections,
  transfer-factor equations and a pair of limiting integral formulas
  for each weighted value. At each parameter the finite sums use matching
  coefficients, discriminants and weights, with measure-preserving maps
  of the quotients induced by the tuple action. Integrability and convergence
  on the products of the normalized units are required. Each unit is the
  indicator divided by the subgroup's mass in the fixed Haar coordinates.

## Dependencies and range

The first conclusion uses `MWIntegralLevelsStatement`,
`MWClassLocalizationStatement`, `MWGoodPositionStatement`,
`HyperspecialAdjointPositionStatement`, `HyperspecialUnitStatement`,
`AdjointInnerHaarStatement` and `MWWeightedTransportStatement`. They give
agreement off one finite set, the common test at \(V\), the choice of a
right correction to each given transporter and the change of variables
for the weighted integrals.

The distribution conclusion further uses `MWOrdinaryHyperspecialStatement`
with `UntwistedLevelConjugacyStatement`, `MWUnitTransferStatement`,
`OrdinaryRestrictionStatement`, `OrdinaryRecursionStatement`,
`HyperspecialIndependenceStatement`, `OrdinaryHyperspecialStatement` and
the same unit and Haar results. The ordinary comparison can enlarge past
the discrepancy set while keeping the class and tests at \(V\).

The smaller-group assumptions enter through the child expansions and
the two `PermittedSetting`s. Each requires the ordinary input laws, a
collection closed under proper auxiliary groups, local comparison rows
there, products and elliptic Global Theorem 1 at the setting and on those
children, and the stable-factor condition at the setting. This includes
the proper-Levi inputs of `Products` and `GlobalOne`. The ramified set
of each chosen setting must be contained in \(V\). The local laws cover
any exceptional places of `Vfund` outside \(V\) via `extra`. In particular,
using this result at all permitted \(V\) requires those local inputs even
at the exceptions to Arthur's weighted fundamental lemma hypothesis.

Construction of the arithmetic presentations, identification of the
ramification sets with the required ones, and the local transfer, germ
and weighted inputs remain external. The implication uses no twisted
global stabilization theorem.
