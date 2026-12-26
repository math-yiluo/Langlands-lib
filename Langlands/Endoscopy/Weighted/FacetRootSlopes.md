# Root depths and toral displacement

The module `Langlands.Endoscopy.Weighted.FacetRootSlopes` works in
`Langlands.Endoscopy.Weighted.Facet.SubsystemMotion`. It treats the step of
reconstructing a point of the apartment from bounds supplied separately on
its root lines.

## Filtration with individual thresholds

Fix a chart $C$ on a root set $R$. Write $X$ in the split coordinates
`C.expand.symm` as a toral part $Y$ and coefficients $x_a$ for $a\in R$.
For a function $q:R\to\mathbb Q$, `rootBound C q d X` means

$$
\operatorname{ord}(Y(\chi))\ge d\quad\text{for every character }\chi,
\qquad \operatorname{ord}(x_a)\ge d-q(a)\quad(a\in R).
$$

The valuation here is `LocalField.algebraicExtensionAddValuation` on the
separable closure. This definition comes from [the split Lie filtration](FacetBase.md)
by allowing arbitrary rational offsets in place of the evaluations of a toral
point. The lemma `splitBound_iff_rootBound` identifies these bounds with
`C.splitBound z` whenever $q(a)=z(\alpha_a)$ for every root $\alpha_a$.

## Recovering a point

`exists_toral_of_root_inequalities` assumes the three inequalities

$$
 q(a)+q(-a)\le 0,\qquad
 q(a)+q(b)\le q(c)\text{ if }\alpha_c=\alpha_a+\alpha_b,\qquad
 \sum_{a\in R}q(a)\ge 0.
$$

Here $-a$ denotes the index with opposite root. These hypotheses are motivated
by the behavior of a filtration under root brackets and by comparison of
volumes. The lemma takes them as numerical hypotheses.

The proof uses `C.L.index` and `C.L.weight` to work with the root datum of
the split pinning. Negation permutes the indices, so the sum of the left
sides of the first inequality equals twice the total sum. Each summand is
nonpositive and the sum is nonnegative. Thus $q(-a)=-q(a)$. For a root sum
$c=a+b$, applying the second inequality also to $a=c+(-b)$ gives equality
$q(c)=q(a)+q(b)$.

The simple roots are linearly independent over $\mathbb Z$. Prescribe the
values $q$ on these roots and use `Module.Baer.of_divisible` for $\mathbb Q$
to extend the resulting homomorphism to the character lattice. Induction
on positive roots by addition of a simple root proves the value formula on
positive roots. Negation proves it on the rest. Composing with `C.L.weight`
gives the required rational toral point $z$.

## Galois stability and central directions

Suppose $C$ realizes a transport $t$ and $w$ satisfies its position equations.
Assume the three inequalities above, stability of `rootBound C q` at every
rational depth under the absolute Galois group, and agreement
$q(a)=w(\alpha_a)$ on a subset $S\subseteq R$.

`exists_displacement` proves that the filtration is `C.splitBound (w + c)`
for a transport-invariant rational direction $c$ vanishing on all roots of
$S$. The position $w+c$ has the prescribed offsets on all of $R$.

First `Chart.Realizes.position_iff` from [FacetGaloisBound](FacetGaloisBound.md)
shows that $z$ satisfies the position equations. Subtracting the equations
for $w$ cancels the affine shifts, so $z-w$ is invariant on the roots.
Average $z-w$ over the finite image of the transport on the character
lattice, given by `weightImageStatement` from
[FacetWeightImageProof](FacetWeightImageProof.md). Right multiplication
permutes this group, proving invariance of the average $c$ on the whole
lattice. Each summand before division by the group order agrees with
$z-w$ on the roots. Consequently $w+c$ has the same root values as $z$,
and the agreement on $S$ gives the asserted vanishing of $c$ there.
