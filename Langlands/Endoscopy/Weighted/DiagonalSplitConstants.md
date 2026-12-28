# Constants of the finite toral splitting field

The discussion after Proposition 15.1 in C. Halleck-Dubé, *The weighted fundamental lemma for non-split groups*, p. 135, uses a split rational marking at infinity to compare geometric and arithmetic monodromy. The same comparison enters the proof of (17.2.3) on p. 177. Here we prove the constant-field property behind this argument for the finite lift of the diagonal pencil.

Write $k$ for the finite base field, $q=|k|$, $E$ for the function field of the covering curve and $T$ for the [finite splitting field](DiagonalFiniteLift.md). Suppose the section satisfies the prescribed jet, split, auxiliary and open conditions and the order of the ambient Weyl group is a unit in $k$. Then `FiniteLift.constant_field` gives
$$
\{x\in T\mid x\text{ is algebraic over }k\}=k.
$$
The assertion applies to the common field used by the two [paired lifts](PairedDiagonalLift.md).

## The split specialization

On the chart at infinity the multiplier in the Frobenius transport formula is one. Hence the marked evaluation on the descended cover chart, initially valued in the finite extension $K$ of $k$, is fixed by arithmetic Frobenius. Its values lie in $k$. Factoring through the image of $k\to K$ gives the algebra homomorphism of `DiagonalPencil.rationalMarking`. The formula `rationalMarking_spec` recovers the original evaluation after extending scalars.

Let $Z$ be a regular toral vector over $k$. By `LeviQuotientChart.split_fibre` every geometric vector above its invariant point is regular and fixed coordinatewise by the $q$-power map. Indeed the Levi discriminant is a product of nonzero root values. The regular fibre is a single Levi Weyl orbit, and each translation is given by an integral transformation of the character lattice. It permutes ambient roots and preserves rationality.

## Lifting the marking

`LeviQuotientChart.rational_specialization` works over an integrally closed domain $A$ with fraction field $E$, a Galois extension $T/E$ and a regular split specialization of an integral invariant point. The generic toral lift in $T$ is assumed to transform under a faithful homomorphism $w$ from the Galois group to the Levi Weyl group. Let $r:A\to k$ be the specialization. It is surjective because it is a $k$-algebra map.

By [residue Frobenius lifting](AuxiliaryResidue.md), there are a map $\varphi$ from the integral closure of $A$ in $T$ to $\bar k$ above $r$ and an automorphism $\sigma\in\operatorname{Gal}(T/E)$ such that $\varphi(\sigma a)=\varphi(a)^q$. By [specialization of toral lifts](AuxiliarySpecialization.md), the reduction $Y$ has the prescribed invariant point and satisfies
$$
Y(w(\sigma)\chi)=Y(\chi)^q=Y(\chi).
$$
Regularity gives a trivial Weyl stabilizer. Faithfulness now gives $\sigma=1$. Thus every value of $\varphi$ lies in the fixed field of the power map.

For the diagonal pencil take $A$ to be the covering chart at infinity. The [change of trivialization](DiagonalInfinityLift.md) puts the generic invariants in this ring. Evaluation on the polynomial generators gives the split invariant point by the section condition. The faithful action is `coverWeyl`, and the dilation factor belongs to $E$, so the action formula persists in this chart.

Finally the relative algebraic closure of $k$ in $T$ lies in the integral closure of $A$. The restriction of $\varphi$ to this field is injective. Thus each of its elements satisfies $x^q=x$ already in $T$, forcing it to belong to $k$.
