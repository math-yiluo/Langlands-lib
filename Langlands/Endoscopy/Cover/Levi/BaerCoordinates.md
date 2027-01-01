# Coordinates at every signed index

`Langlands.Endoscopy.Cover.BaerCoordinatesStatement` relates the tuple
presentation in T. Kaletha, *On L-embeddings and double covers of tori over
local fields*, Amer. J. Math. 148 (2026), §2 p. 1235, §3.1 pp. 1236–1238
(Definition 3.1.1 and Remark 3.1.3), to `CoverDatum.lifts` and
`CoverDatum.DoubleCover`. The character invariance uses §3.2 pp. 1240–1241.
Source `kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`.

For a torus over a locally compact nontrivially normed field $F$ and
finite Galois normed extension $K/F$, `D.fullLifts` consists of pairs
$(t,x)$ in $T(F)\times(K^\times)^R$ satisfying

$$x_{\sigma a}=\sigma(x_a),\qquad
x_a/x_{-a}=\bar a(t)\quad(a\text{ symmetric}),\qquad
x_a=\bar a(t)\quad(a\text{ asymmetric}).$$

The asymmetric coordinates record the values implicit in Remark 3.1.3.
Galois equivariance forces $x_a\in F_a^\times$. `sampleLift` keeps $t$
and samples $x$ at `O.out` for each signed orbit. The statement asserts
that this gives a continuous group isomorphism with continuous inverse
for the two subgroup topologies. `present` first samples and then passes
to `D.toCover`, retaining an independent central sign in `FullTuple`.
It is an open quotient map, including when $R$ is empty. This is the
signed presentation of the double cover, with one sign even if there
are no symmetric orbits.

The final assertions are pointwise constancy on signed orbits of
$\mathrm{normSign}_a(x_a)$ and $\chi_a(x_a)$ for every `IsCharacterFamily`.
The first uses the norm predicate even away from vertical tuples, where
it need not be interpreted as a character. The second applies to both
χ-data and ζ-data. For symmetric orbits it suffices to transport by Galois.
On asymmetric orbits the label and the character both invert under
negation. These assertions permit splitting the two finite products
when the chosen representatives in the summands and union differ, as
needed for Remark 6.4.6, p. 1285. They require no assumption on the
characteristic, no injectivity of the labels, and no splitting hypothesis
on the torus beyond the availability of the indicated labels over $K$.
