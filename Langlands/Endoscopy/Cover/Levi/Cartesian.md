# A lift identifies its source with a pullback

`Langlands.Endoscopy.Cover.CartesianLiftStatement` is the topological group
form of T. Kaletha, *On L-embeddings and double covers of tori over local
fields*, Amer. J. Math. 148 (2026), §5.1, Definition 5.1.1 and Fact 5.1.2(1),
p. 1258 (`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`).

Take two short exact sequences with maps $A\xrightarrow{i}E\xrightarrow{p}B$
and $A\xrightarrow{i'}E'\xrightarrow{p'}B'$. In `TopologicalGroup.IsSES`
the inclusion is a closed embedding, the projection is an open quotient map,
and the image of the inclusion equals the kernel of the projection. Require
continuous group operations on $E$ and $E'$. Given continuous homomorphisms
$f:B\to B'$ and $g:E\to E'$ satisfying $gi=i'$ and $p'g=fp$, the assertion
is that there is a unique continuous multiplicative equivalence with
continuous inverse given by

$$ E\longrightarrow E'\times_{B'}B,\qquad x\longmapsto (g(x),p(x)). $$

The right side is `GroupTheory.Pullback` with its subgroup topology from
$E'\times B$. In this order $i(a)$ goes to $(i'(a),1)$. This formula records
the sign convention for double covers and the two coordinates determine the
comparison uniquely, including under composition of lifts.

Kaletha takes $B=S(F)$, $B'=T(F)$ and central extensions by a finite abelian
$A$. This generalization also allows nonabelian base groups, as occur for
$M(F)$ in Definition 6.4.1(1), and arbitrary kernels. The rationale is that
exactness allows one to correct any lift of a base point by a unique kernel
element. For continuity of the inverse, near a chosen lift take a small open
neighbourhood in $E$ and project it by the open map $p$. Corrections in $E'$
are small when the first coordinate and the image of the chosen lift are
close. Since $i'$ is an embedding and $i$ is continuous, the corresponding
corrections in $E$ are small as well. This statement concerns a given lift.
It does not address its existence or the cohomological criterion of Fact
5.1.2(2).
