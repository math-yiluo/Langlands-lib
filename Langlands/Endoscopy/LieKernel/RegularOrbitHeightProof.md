# Logarithmic height modulo a regular centralizer

`regularOrbitHeight` proves `RegularOrbitHeightStatement` with exponent
one. Let $F$ be a nonarchimedean local field of characteristic zero and
$G$ a connected reductive group as in that statement. Write $T_y$ for
the rational stabilizer of $y$ and $H$ for `rationalHeight` attached to
$\rho$. For a regular $x$ there is a neighbourhood $V$ such that for
every compact $B$ some $c\ge1$ has the following property. If $y\in V$,
$R\ge1$, $a\in F^\times$, $\log|a|\le R$ and
$a^{-1}\cdot(g^{-1}\cdot y)\in B$, then

$$\exists t\in T_y,\qquad H(tg)\le cR.$$

Here the absolute value is residue-normalized. The auxiliary theorem
`regularOrbitHeight_linear` gives this estimate for any nonempty finite
matrix index type in `Type`. The proof needs only continuity,
subadditivity and vanishing at the identity of the height, so it does not
require the representation to be a closed embedding. Specializing to
the given closed representation on $N+1$ coordinates yields the stated
result, with the same neighbourhood for all compact targets.

## A compact set of representatives

`CartanTruncation.compact_representatives` refines the argument of
`CartanTruncationProof` by keeping track of the stabilizer of the varying
point. Intersect the neighbourhoods of $x$ from
`CartanCompact.compactnessLemma` and `RegularLocal.exists_good_nhds`.
By `RegularLocal.eventually_conj_cartan` and local compactness one can
choose a compact neighbourhood $V$ of $x$ where every $y$ is $u\cdot v$
for some $v$ on the Cartan of $x$ in this intersection. In particular
$T_v=T_x$.

Suppose $p^{-1}\cdot y$ lies in a compact set $D$. Apply the Cartan
compactness lemma to $V$ and $D$ to write

$$u=b t_0,\qquad p^{-1}u=q s,\qquad t_0,s\in T_x,$$

where $b,q$ belong to fixed compact sets. Then
$t=u(t_0^{-1}s)u^{-1}\in T_y$ and $tp=bq^{-1}$. This puts $tp$ in one
compact set $P$ determined by $V,D$ before $y$ and $p$ are chosen.

## The height estimate

Choose a maximal split torus and a generic cocharacter.
`CartanTruncation.compact_cover` supplies a Cartan decomposition with
compact outer factors and middle factor given by the uniformizer powers
$A(\lambda)$. `CartanTruncation.adjoint_coordinates` gives the integral
weights of the inverse action in linear coordinates. These coordinates
are continuous with continuous inverse by finite dimensionality. Use
`Stationary.Norms.fieldNorm` and `Stationary.Norms.field_norm` so that
$-\log\|a^{-1}\|=\log|a|$ for the absolute value in the hypothesis.

Apply `CartanTruncation.compact_return` from `CartanControlledShift` to
$V,B$, with scalar $a^{-1}$. It gives a compact $D$ and $C\ge0$ such that
one can choose $p$ with $p^{-1}\cdot y\in D$ and $H(p^{-1}g)\le CR$.
Take $t$ as above, and bound $H$ on $P$ by $M$ using continuity. Since
$R\ge1$,

$$H(tg)\le H(tp)+H(p^{-1}g)\le M+CR\le (\max(1,M)+C)R.$$

The construction of $V$ used only the regular point and the group. All
choices involving $B$ occur after fixing $V$.
