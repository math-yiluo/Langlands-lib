# Transfer for the split torus twisted by inversion

This is a local example of [simultaneous transfer](../SimultaneousTransfer.md).
The source for the conventions below is Mœglin–Waldspurger (MW),
*Stabilisation de la formule des traces tordue*, vol. 1,
`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
The specialization to inversion is derived here. Lean uses the reduced
coordinates described below. The identification with the general dual-group
and cohomological definitions is a mathematical calculation on this page.

## Source and measures

Let $F$ be a nonarchimedean local field of characteristic zero in universe
zero. Take $G=\mathbb G_m$, $\theta(x)=x^{-1}$, $\widetilde G=G\theta$,
$\mathbf a=1$ and $\omega=1$. The coordinate $p$ represents $p\theta$.
`space` uses the bitorsor of this automorphism. Its conjugation by $x$ sends
$p$ to $p/x^2$ (`conj_eq`). Every point preserves the unique Borel pair.
The full centralizer is $\mu_2$, abelian with trivial identity component,
so every point is strongly regular (MW I.1.3 p. 5). There are no roots, hence
no further root exclusions. All points are conjugate over an algebraic
closure. The rational orbits are indexed by
$A=F^\times/(F^\times)^2$, written additively in `Classes`.
`cls` is the quotient map and `rep` uses `Quadratic.rep`.

Fix any Borel Haar measure $dg$ on $F^\times$. Give the trivial connected
centralizer mass one. Its left quotient has measure $dg$ in the group
coordinate, as in `QuotientIntegration.integral_trivialQuotientMeasure`.
The differential of inversion is $-1$ on the one-dimensional toral Lie
algebra. Both $D^{\widetilde G}(p)$ and $d(\theta^*)$ of MW I.2.4 pp. 34–35
are therefore $|2|_F$, with the residue-normalized absolute value. Put
$r=\sqrt{|2|_F}$ (`root`). For $f\in C_c^\infty(F^\times)$ the form
`orbital dg p` is

$$ I(p,f)= r\int_{F^\times} f(p/x^2)\,dg(x). $$

`orbit_integrable` proves convergence. `kpTrace_isProperMap_pow` gives
properness of squaring. Precomposing with inversion and postcomposing with
multiplication by $p$ retain properness, so the inverse image of the compact
topological support contains the support of the continuous integrand and
is compact. This allows addition under the integral. The test space of
`source` is `HarmonicAnalysis.SchwartzBruhat` with these forms at `rep a`.

## Why the data are quadratic characters

In MW I.1.5 pp. 8–9 the dual group is $\mathbb C^\times$ with trivial Weil
action and the dual twist is inversion. The connected dual centralizer of
any $s\widehat\theta$ is trivial. Hence $G'=1$ and the endoscopic subgroup
in $\mathbb C^\times\times W_F$ is the graph of a continuous homomorphism
$g\colon W_F\to\mathbb C^\times$. The trivial cohomology class has only
the trivial cocycle since the Weil action is trivial. Thus the condition
on the graph is $g(w)^{-1}=g(w)$. Conversely any such graph works, is
closed, and projects isomorphically onto $W_F$. Dual conjugation fixes
each graph and the $s$-coordinate is immaterial modulo the dual center.
Both connected centers in the ellipticity criterion of I.1.14 p. 24 are
trivial. The torus map of I.1.5 is the quotient by the image of squaring
as an algebraic torus map, with trivial target. The unique Borel pairs give
a diagram with the point of $\widetilde G'$ for every $p$ (I.1.10 pp. 13–14),
so every datum is relevant.

By the split torus character correspondence of I.1.13 pp. 23–24, the
choices of $g$ are equivalently the characters of $A$ with values in
$\mathbb C^\times$. These are continuous on pullback since squaring has
open image (`LocalField.powerMapProperties_units_field`). `Datum` uses
`AddChar` with complex values, necessarily nonzero because the domain is a
group. The set is finite by finiteness of the square class quotient and
linear independence of the characters.

Take the trivial auxiliary extension, so $C_1=1$ and $\lambda_1=1$.
The stable test is a scalar with evaluation the identity (`point`), using
mass one on both the group and its centralizer. This agrees locally with
the source connected-centralizer measure. In I.2.6 pp. 39–40 an
automorphism acts by transport of the auxiliary data and the factor.
Conjugating the graph changes nothing, the auxiliary map is the projection
to $W_F$, and the same factor is retained. The action on the point tests
is therefore trivial. Neither group has proper Levi subgroups.

## Matching and the two statements

In the bifacteur of MW I.2.1–2 pp. 28–33 the product over roots is empty.
The simply connected derived groups are trivial. Thus $U=1$, $T_1=G$,
and $S_1=(G\times G)/\operatorname{diag}^{-}G$ identifies with $G$ by
multiplication. At $p,q$ its element is $p/q$. All Weyl lifts and root
cochains are trivial, giving $t_T(w)=g(w)^{-1}$ on both sides and hence
the diagonal cocycle $g^{-1}$ on the dual side. The inverse pairing of
p. 32 is $\chi([p/q])$, where $\chi$ corresponds to $g$. Inversion of a
quadratic character leaves it unchanged. Normalizing the factor at $p=1$
gives `factor χ p` equal to $\chi([p])$.

There are two rational components of the full stabilizer. Consequently
`rows` implements exactly the p. 35 formula in these coordinates,

$$ T(f)_\chi=\sum_{a\in A}\frac{r\,\chi(a)}{2}\,I(\operatorname{rep}(a),f). $$

The factor $1/2$ occurs once. Both square roots matter in residue
characteristic two. `OrbitStatement` asks for the orbit classification,
cardinality of the stabilizer, independence of representatives for the
integral, nontriviality of $A$, and surjectivity onto all orbital value
vectors. `TransferStatement` asks for nontriviality of the datum set and
`NonarchimedeanStatement` for `diagram` and `rows` (MW I.4.11(i) pp. 95–96).
Here every class is cuspidal and all stable families are compatible. The
matrix of characters is the finite Fourier transform in the elliptic
comparison of I.4.12 p. 97, up to the displayed scalar. This module states
both targets. The example has no proper Levi comparison.
