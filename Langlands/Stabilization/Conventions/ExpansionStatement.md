# Trivial twist in the geometric recursion and the endoscopic sums

`Langlands.Stabilization.Conventions.TrivialTwistExpansionStatement`
compares two operations on common test and transfer data. It uses the
functions `mwCoefficient` and `arthurCoefficient` of
[Coefficient.Global](../Coefficient/Global.md) for every representative.
The weights of the input families and transfer system are replaced by
these formulas. Their equality is a conclusion of the comparison at the
level of distributions and coordinates, with no equality of weights
assumed.

## Geometric coefficients

Take a number field, geometric tests, a distribution basis and
`C : CoefficientFamilies D` in the sense of the [geometric recursion](../Geometric/CoefficientFamilies.md).
For each proper representative choose `GlobalData` for its actual
endoscopic datum. The ambient matrix model is reductive and each
endoscopic dual has a diagonal Cartan. The representatives are
`GlobalStandardEndoscopicDatum`. Thus the twist is the identity and
the prescribed class is trivial. The cocycle used for a representative
need only be locally cohomologous to the trivial one.

Write $M$ and $B$ for the families obtained by
[`withEllipticWeights`](Expansion.md) with $i(G,G')$ and
$\iota(G,G')$, respectively. The statement identifies the following
quantities for $M$ and $B$.

* The endoscopic coefficients `aEndEll` and `aEnd`, and in the
  quasi-split case the residual coefficients `bEll` and `b`.
* For either range in each semisimple part, the proper distribution
  and the coordinates of the residual and endoscopic distributions.

If the transfers match the bases (`MatchesBasis`), evaluating the
proper distribution of $B$ on $f$ gives `transferredPart` with MW's
weights and **any** matching tests $g_e$ on the auxiliary groups.
This is the sum of $i(G,G'_e)c_xS_{e,d}(g_e)$ over the fibre support.
The stable interpretation of the residual is for the quasi-split case.
For the elliptic interpretation one uses admissible inputs as in
`CoefficientFamilies.EllipticInputs`. The coordinate identities
themselves do not require the support restrictions.

## Full and proper sums

Use the [ordinary transfer system](../Ordinary/FormalReduction.md)
with a finite index set, a reductive matrix model and elliptic
`GlobalData` as above. Here the comparison allows an arbitrary secondary
cocycle for each datum over the untwisted group. This includes both
standard data and the locally trivial representatives used globally.
The rational coefficient formulas are evaluated on these data.

Let $S_e$ be transfer-invariant forms and $g_e$ any transfers of $f$.
Write $m_e=i(G,G'_e)S_e(g_e)$ and let $P$ be the sum of $m_e$ over all
indices except `self` when present. The full sum of the $m_e$ is
Arthur's full sum with the transfers chosen by `transferValue`.
For Arthur's system with the weights $\iota(G,G'_e)$, `endoscopicSum`
is $P$, `stableForm` is $I(f)-P$ and `endoscopicForm` is $P$ plus
$I(f)-P$ when `self` is present, or just $P$ otherwise. The full-sum
identity compares two sums over the same list. The proper-sum formulas
use the inductive prescription for the self term.

These identities apply to the geometric form and to each spectral
component by taking the corresponding $I$ and $S_e$. They compare
normalizations for given distributions, transfers and finite lists.
They do not construct the transfers, establish stability or assert the
analytic trace formula.

## Formulas and editions

* J. Arthur, *A stable trace formula I. General expansions*
  (`arthur-stable-trace-formula-I`), preprint pp. 92–95, (7.1)–(7.4),
  and pp. 131, 141, (10.1)–(10.2), (10.14)–(10.15). The endoscopic
  form is the proper sum plus $\varepsilon(G)S^G$.
* J. Arthur, *The endoscopic classification of representations*
  (`arthur-2013-endoscopic-classification`), §3.2, (3.2.3) p. 134 and
  (3.2.4) pp. 135–136. The full spectral sum has weight $\iota(G,G')$.
  The finite list is taken for fixed ramification.
* C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des
  traces tordue* II (`moeglin-waldspurger-2016-twisted-stabilization-2`),
  VI.5.1 pp. 692–693 and VI.6.2 p. 706 for $i(\tilde G,G')$,
  VI.5.2 p. 694 for subtraction of the proper transfers, VI.5.4 p. 696
  for their sum with the distinguished term, VI.5.9–10 pp. 704–705
  and X.8.1 (1) p. 1241 for the geometric and spectral sums.
