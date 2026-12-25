# Interpolation and uniqueness for the two Shalika expansions

`Langlands.Stabilization.Ordinary.Local.shalikaCoordinates` proves
[`ShalikaCoordinatesStatement`](ShalikaCoordinates.md), the interpolation
and recovery step of Arthur, *A stable trace formula III. Proof of the main
theorems*, §3, printed pp. 31, 33–34 and 36–38, (3.4) and (3.7)
(`arthur-stable-trace-formula-III`, SHA-256
`47e66b17ffa93aa45ef0be2ccedabfb250685e04521dadcef6874c8dff8e63db`).
It uses the orbital family's fixed Haar coordinates throughout.

Write $K$ for the subspace of `A.Q` cut out by eventual vanishing along
$F$. The supplied basis $b$ of $K^\perp$ is finite. By duality the local
quotient $Q_F=A.Q/K$ is finite dimensional too. In `exists_shalika_test`,
the functional sending each $b_j$ to $c_j$ is precomposed with the
canonical identification $Q_F^*\simeq K^\perp$. Reflexivity realizes the
resulting functional on $Q_F^*$ as evaluation at a vector of $Q_F$.
Lifting that vector through the two quotient maps gives a test with all
prescribed values. Hence the map from tests to tuples of values is
surjective, so it admits a linear section $s$.

For each fixed $f$ the regular evaluation $e_i(f)$ eventually equals
$g(e_i)(f)$ by the germ condition. `shalika_expansion` applies evaluation
at $f$ to the finite basis expansion of $g(e_i)$, obtaining the sum of the
Shalika coordinates times $b_j(f)$. This yields the expansion with
coefficients $c_j$ when $b_j(f)=c_j$.

Conversely, if the prescribed expansion holds on the detecting set near
the class, compare it with the expansion of $[s(c)]$. The difference
$f-[s(c)]$ has zero regular evaluations there. Detection puts it in $K$,
so every $b_j$ kills it. This gives $b_j(f)=c_j$ without a uniform choice
of neighborhood across all tests. The argument applies to both quotients
and uses no weighted comparison or stabilization theorem.
