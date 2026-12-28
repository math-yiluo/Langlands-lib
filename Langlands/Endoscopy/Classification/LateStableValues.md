# The individual stable evaluations on one Hecke fibre

`LateStableValuesStatement` gives the `StableLifts.Values` hypothesis of
[LateStableEvaluationStatement](LateStableEvaluation.md). It concerns the
stable terms on the right of Arthur, *The Endoscopic Classification of
Representations*, (7.4.7), p. 418. Compare Mok, *Endoscopic classification
of representations of quasi-split unitary groups*, §8.4, (8.4.1)–(8.4.3).
It is a conditional combination of two earlier steps.

Take the globalization $\Gamma$ of an [assembly](LateAssembly.md) and the
parameter $\psi$ obtained by embedding its blocks in the ambient cuspidal
data, as in [LateHeckeFibre](LateHeckeFibre.md). The assembly keeps the
same blocks and auxiliary places as the simple lifts. For each datum $d$
let $V_d$ be `H.contribution P q₀ C' ψ d`, the form obtained with the
composite transfer to the ambient Hecke classes. The family $y$ vanishes on
listed data outside the active set at the specified level. Write $X$ for
the component group, $s$ for the Arthur element and $m$ for the global
orbit count. The transfer values $T$ are indexed by $X$.

## The original datum

With $d$ the original datum, the conclusion is

$$V_d(y_d) = (m/|X|)\,\epsilon(s)\,T(0).$$

There are two alternative inputs.

* `Late.IsolatedSimple` records the simple part of a preliminary comparison
  and vanishing at all other simple data. This is the single remaining
  term argument of Arthur, Lemma 5.1.2 and Corollary 5.1.3, pp. 257–258.
  A second Hecke system on the ambient stage uses the same $P$ and $\psi$.
  Its designated contribution equals $V_d(y_d)$ and has nonzero weight.
  The weighted series over the supplied set of simple data sums to that
  weight times the predicted expression. The comparison, the choice of
  simple data, the identification on the transferred test and vanishing
  off the designated datum are inputs. This condition makes no assertion
  about which ranks or groups supply these inputs.
* `Late.Supplement.Defect` gives the hypotheses of
  [LatePrincipalStatement](LatePrincipal.md) for a test family on the
  original datum. These include the defect formula of Lemma 5.1.4, a
  supplemented block, the comparison and separation at detecting places,
  and the smaller-degree and single-block nonvanishing arguments of
  Lemma 7.3.2, pp. 405–406. The stable side is $V_d$ on the entire test
  family. One member has test $y_d$ and standard value $T(0)$.

## Proper data

The hypotheses on the ambient class are ellipticity, separation and
injectivity of the class map, with the rank hypotheses below the ambient
standard degree. For each proper datum $d$ assume a product expansion
summing to $V_d(y_d)$ and a [dictionary](LateSmaller.md) for that product.
This gives the lower stable formulas and identifies their lifts with the
lifts at $d$, respecting orders, split signs and the values of $T$. It is
here that the smaller-degree induction of Arthur, Corollary 4.1.3 and
remark, p. 170, is used. The resulting value is the sum over these lifts
of the split sign times the transfer value divided by the order, before
multiplication by the datum weight.

The theorem does not construct the comparison data, the factorization,
the incidence of lifts or their transfer dictionary. Matching to an
ordinary test and identifying the split signs with shifted epsilon values
are separate steps in `LateStableEvaluationStatement`.
