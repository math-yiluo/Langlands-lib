# The regularized unramified character in rank one

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.4.1, pp. 1178–1179, equation (1) and the following definition, give the
symmetric logarithmic derivative and the sum over weights. The growth lemma
on pp. 1182–1183 reduces the rank-one bound to estimates for these symmetric
terms. `RankOneStatement` gives the regularity and this reduction.

Choose a unit coordinate on the measured relative line. Index the pairs of
opposite nontrivial weights by a finite type $I$. For a representative $\alpha_i$
write $d\alpha_i=a_i$ in this coordinate. Thus $a_i\ne0$ and
$d^{\tilde G}(\alpha_i)=d^{\tilde G}(-\alpha_i)=|a_i|/2$ in the normalization
of p. 1179. `OppositeWeights` records $a_i$ as `slope` and the two partial
$L$-functions as `L` and `M`. They have Euler denominators related by
coefficientwise conjugation, the duality and unitarity input of `PairedRatio`.
The indices of the Euler products are the places outside the omitted set, with
residue cardinalities $N_v>1$.

Put $f_i(s)=L_i(s)/L_i(s+1)$, $g_i(s)=M_i(s)/M_i(s+1)$. Define

$$
 h_i(s)=\tfrac12\left(\frac{f'_i}{f_i}(s)+\frac{g'_i}{g_i}(-s)\right),\qquad
 r(z)=\sum_i |a_i|\,h_i^{\rm reg}(a_i z).
$$

`regularPair` takes the meromorphic normal form of $h_i$. This fixes its value
at each removable singularity using the analytic extension. `rankOne` is $r$.
`rankOneSum` adds the original `maximalWeight` contributions for $\alpha_i$
and $-\alpha_i$ using their respective scalar arguments. The equality with $r$
is on punctured neighborhoods at every complex point. The statement asserts
meromorphy of $r$ and analyticity at each point with real part zero.

For the growth assertion, assume for each $i$ that
$h_i^{\rm reg}(ix)/(1+|x|)^{n_i}$ is integrable with respect to Lebesgue
measure on the real line. Then $r(ix)/(1+|x|)^n$ is integrable for any additive
Haar measure, with $n=\max_i n_i$ (zero for an empty index type). The estimates
for the individual pairs, obtained in X.4.1 from the untwisted analytic theory
and induction through endoscopic groups, are inputs here. The conclusion uses
`GlobalWeightedCharacter.WeightedL1` from the twisted trace formula.
