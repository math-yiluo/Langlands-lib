# A finite congruence criterion for the common real scale

The common parameter in AGIKMS, Appendix E, proof of Lemma E.3.1,
p. 198, must occur at arbitrarily large scales with the prescribed
central character. Arthur, *The Endoscopic Classification of Representations*,
§6.2, pp. 310–311 and Remark 2 on p. 319, tests central characters on
a diagonal subgroup. In particular the compact two-dimensional special
orthogonal group has a finite test subgroup in that construction. See
`ProductGlobalization` for the distinction between the tests on the
constituents and the chosen centre on the product. This module gives an
internal criterion for their simultaneous compatibility.

For `RealData` with tested centre $Z$, a `CentreChart` assigns characters
$a_i$ of $Z$ to the **orthogonal planes**, with a common positive exponent
$e$, and fixes a denominator character $b$. The hypothesis `Reads` requires
that every discrete presentation with marked weights $k$ have character

$$
   W(k)/b, \qquad W(k)=\prod_{i\text{ orthogonal plane}} a_i^{k_i/2}.
$$

This form accommodates torus exponents and a fixed shift such as the
restriction of a half-sum of positive roots. The comparison is a genuine
hypothesis, as `RealData.centre` is an arbitrary function of the standard
class. It includes compatibility with all presentations of a given class.
In particular a choice on a full oriented circle need not descend, and a
nontrivial circle coordinate need not have finite order. No formula for
an actual packet or triviality on that whole circle follows here.

`weight_scaled` uses evenness of each relevant starting weight to extract
$n$ from the product, giving $W(n\mu)=W(\mu)^n$. `weight_pow` shows
$W(\mu)^e=1$. With `DirectSumLStatement`, `RealData.AcceptsStandard` and
`Reads`, the real occurrence criterion of `ProductRealImage` thus becomes
oddness of $n$ and equality of $W(\mu)^n/b$ with the prescribed character.
`occurs_period` proves invariance under adding twice a multiple of $e$.

Write $M_T,M_U$ for the two moduli of `ProductCentralTests` and put
$R=2M_T M_U e$. `common` adds a sufficiently large multiple of $R$ to a
single odd occurrence balanced in both fields. This preserves all three
character tests and implies the prescribed separation of the weights.
Conversely `common_iff` reduces any simultaneous admissible scale modulo
$R$. Thus one can test just the residues $0\le r<R$, without imposing the
separation bound on the residue itself. `corrected` specializes to the
finite prescriptions corrected at scale one, assuming $W(\mu)/b$ has the
required value there. Realizing those finite prescriptions globally is a
separate condition.
