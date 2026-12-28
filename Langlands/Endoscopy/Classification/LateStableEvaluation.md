# From individual stable multiplicities to the shifted trace

## Scope

Arthur, *The Endoscopic Classification of Representations*, p. 418,
specializes the stable multiplicity formula on the right of (7.4.7).
For the original group the relevant input is Lemma 7.3.2, (7.3.9),
pp. 405–406, with its implicit induction hypothesis on the complement
of the elliptic family. For a proper product one uses the global
induction in smaller degrees as in the remark after Corollary 4.1.3,
p. 170. The sign comparison is Lemma 4.4.1, p. 196. Mok, *Endoscopic
classification of representations of quasi-split unitary groups*,
§8.4, pp. 238–239, obtains (8.4.2) from (8.4.1) using Hypothesis 6.1.1
and the nongeneric local conditions, and then passes to the discrete
trace.

`LateStableEvaluationStatement` carries out the finite specialization
from these individual evaluations in the discrete block model. The
parameter is the image of the blocks of the [globalization](LateGlobalization.md)
under the [cuspidal embedding](LateHeckeFibre.md), at exactly the degree of
the local key. It uses number fields in `Type` as in the Hecke comparison.
The ambient form, discrete copies and contributions at the endoscopic
data all use the same transfer and the same parameter.

## Individual inputs

Write $X$ for `Late.components`, $m$ for `Late.orbitCount`, and $s$ for
[the Arthur element](LateArthurShift.md). Thus $m$ retains the possible
even orthogonal orbit factor. `Late.StableLifts` supplies a finite set of
data covering the active level and the [orbit and stabilizer data](../GlobalPacket/Exhaustion/EllipticOrbits.md)
for $\mathrm{Fin}(m)\times X$. The coefficient $\iota$ agrees with the
orbit weight. The original datum has coefficient one and accounts for
exactly the lifts over zero. Each lift has a binary representative for
its image $t\in X$.

For a matching family $y$, `StableLifts.Values` is applied to the actual
Hecke contributions $V_j(y_j)$. The transferred tests vanish on the
added inactive data. The inputs for the values are

* $V_G(y_G)=m|X|^{-1}\epsilon(s)T(0)$ at the original datum,
* $V_j(y_j)=\sum_p |S_{jp}|^{-1}(-1)^{b_{jp}}T(t_{jp})$ at every proper
  datum. Here $p$ runs over its lifts, `parts` gives the component order
  $|S_{jp}|$, and $b_{jp}$ is the [internal parity](LateSplitSign.md)
  of the associated partition.

$T$ denotes the unshifted transfer values and can vary with the test.
The incidence, the two individual stable formulas, the compatibility of
pair factors under the embeddings and the odd-length pair condition are
inputs. This step does not establish the analytic hypotheses of
Lemma 7.3.2 or the smaller-degree stable formulas, or identify $T$ with
a product of local distributions.

## Conclusion

Assume Hecke specialization and the ordinary evaluation on this fibre.
For each matching level test as above the invariant form equals

$$\frac{m}{|X|}\sum_{z\in X}\epsilon(z)T(s+z).$$

The series of discrete characters with their original nonnegative
integral multiplicities has this same sum in the sense of `HasSum`.
The coefficient is the one in [the earlier comparison](EarlierComparison.md)
before dividing by the orbit factor. No packet decomposition on the
ambient group is used.
