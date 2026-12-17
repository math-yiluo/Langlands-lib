# Branch evaluation for the fixed Weil group

Let \(C\) be a finite commutative algebra over a commutative ring \(R\),
let \(F\) be a field over \(R\), and put \(B=F\otimes_R C\). Let a finite
group \(W\) act on \(C\) and on an abelian group \(X\). Suppose that
\(x:B\to L\) is a point over a finite Galois extension of \(F\), that its
\(W\)-translates are distinct and that \(\dim_F B=|W|\). Assume that
\(\theta:I\to\operatorname{Gal}(L/F)\) is surjective and
\(\pi:I\to W\) satisfies \(\theta(i)x=x\circ\rho_F(\pi(i))\), where
\(\rho_F\) denotes the action on \(B\).

`FixedWeilDescentStatement` concerns `FixedWeil.points` of the cover over
\(F\) and of the normalized cover over \(R\). In the latter case the cover
algebra is the integral closure of \(R\) in \(B\). On the first group,
`weilGenericEval` swaps tensor factors and evaluates by \(x\). On the
second, `weilNormalizedEval` removes the tensor factor \(R\) and evaluates
via the inclusion into \(B\). Both homomorphisms are injective. The first
has image the characters \(p:X\to L^\times\) such that
\(p(\tau(\pi(i))m)=\theta(i)p(m)\). The second has the further condition
that all \(p(m)\) are integral over \(R\).

On the normalized generic cover evaluate using the composite of \(x\) with
`NormalizedCover.generic`. After pullback from the original generic cover
this gives `weilGenericEval` of the original point. After restriction of an
integral section to \(F\) it gives `weilNormalizedEval` of that section.
These are equalities for the cover and coefficient maps of `FixedWeil`.

This form of pointed orbit descent transfers the character calculation in
Ngô §3.9 to the two fixed Weil functors used in the comparison with the
normalized model. The tensor symmetry and tensor unit isomorphisms account
for the order of factors in these functors.
