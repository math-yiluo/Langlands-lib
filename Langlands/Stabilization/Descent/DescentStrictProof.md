# From the stabilizer tower to strict induction

`descentStrict` proves [DescentStrictStatement](DescentStrict.md). The
comparison comes from Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, III.6.1, pp. 376–379, and the equality argument
of III.6.2, p. 382. Vol. 2, VII.3.3, p. 790 defines the exceptional locus
used in VII.5.9, p. 830. The proof takes the [rank inequalities](DescentRank.md)
and the [scale computation](NonstandardBound.md) as premises.

## Degree and equality for one component

Let \(\Gamma\) be the absolute Galois group. For a simple vertex \(i\),
`absoluteDegree` writes the sets in the definition of `degree` as the
orbit of the set of root indices of its entire connected component.
Thus the relevant stabilizer \(U\) preserves that set and may permute its
members. Let \(V\) be the stabilizer of the selected twist cycle \(a\).
The reduction supplies \(U\subseteq V\). Orbit–stabilizer and the index
formula for this inclusion give `Reduction.degree_eq_index_mul_copies`,
\[
 \deg(i)=[\Gamma:U]=[\Gamma:V]\,[V:U]=b d.
\]
The orbit of the component is finite and nonempty, so this product and
both factors are positive. In `cycleSum`, invariance of the mass makes
the sum over the orbit of \(a\) equal to \(b\operatorname{mass}(a)\).
Each omitted cycle contributes a strictly positive term. Hence the orbit
sum equals the total exactly when the orbit is all of \(\Omega\).

For a shape \(H\), period \(c\) and cost \(q\), `compareCycle` uses
`Fits` and the assumed upper bound on the total to obtain
\[
 b d q\le b\dim H\le b c\dim H\le
 \sum_{x\in\Omega}\operatorname{mass}(x)\le n.
\]
If the endpoints agree, cancellation of \(b\) and the rank criterion
give \(d=1\) and `Full`. Relative index one implies \(V\subseteq U\),
so \(U=V\). Also \(\dim H=\operatorname{mass}(a)>0\), which allows
cancellation in \(\dim H=c\dim H\) and gives \(c=1\). The last two
comparisons give transitivity and total mass \(n\). These are the five
conditions of `Saturated`. Conversely they force equality in every step.

## Why equality makes the parameter exceptional

The global argument assumes `Geometry`. It supplies the component
profiles, reductions for nonzero costs, and `Folding` and `Marked` in
the saturated case. It also supplies `FullCentre` for particular triplets.

In a saturated reduction we have `Fits` with one copy. The proof of
`particular` excludes even type \(A\) by `Full`. Induction on `Fits`
gives \(m\ge 2\) for \(A_{2m-1}\) and \(m\ge 4\) for \(D_m\), including
the change of orientation at rank two. Thus the supplied involutions of
those diagrams or of \(E_6\), and the order-three automorphism of \(D_4\),
satisfy `ParticularDiagram`. Together with the trivial character class
and the pinned model in `Folding`, this proves `Particular`.

For the torus coordinate, `central` uses `Marked` and the fibre relation
in [StableParameters](StableParameters.md) to write
\[
 \mu=[z(t/\theta(t)),e]=[1,z\cdot e].
\]
By `FullCentre`, every Weyl element fixes this point. In particular,
\(\omega(\sigma)\mu=\mu\), while `Pair.fixes` gives
\(\omega(\sigma)\sigma(\mu)=\mu\). Cancelling the permutation
\(\omega(\sigma)\) proves Galois invariance of \(\mu\). The pair itself
therefore witnesses membership in `centralClasses`, and its class is
[exceptional](ExceptionalParameters.md).

Finally, the profile clause of `NonstandardBoundStatement` computes the
cost at each vertex. A zero cost cannot give equality in positive
dimension. For every other cost the component comparison gives the weak
bound, with equality forcing exceptionality as above. The finite supremum
therefore satisfies the weak bound in all dimensions and the strict bound
off the exceptional locus in positive dimension. Positivity also covers
the empty diagram, whose supremum is zero.
