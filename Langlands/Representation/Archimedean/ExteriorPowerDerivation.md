# The derivation action of endomorphisms on exterior powers

Let \(M\) be a module over a commutative ring \(R\) and let \(q\) be a natural
number. An endomorphism \(A\) of \(M\) acts on the exterior power
\(\bigwedge^q M\) by the derivation rule
\[
D_A(x_1\wedge\cdots\wedge x_q)=\sum_{i=1}^{q}
x_1\wedge\cdots\wedge A x_i\wedge\cdots\wedge x_q .
\]
Over \(\mathbb C\) and for finite-dimensional \(M\), it is the derivative of
the functorial action \(g\mapsto\bigwedge^q g\) along curves through the
identity, as `hasDerivAt_exteriorPower_map` below shows.

## Construction

`exteriorPowerDerivation q` is the \(R\)-linear map
\(A\mapsto D_A\) from \(\operatorname{End}_R M\) to
\(\operatorname{End}_R(\bigwedge^q M)\). For fixed \(A\), the right side of the
displayed formula is multilinear in \((x_1,\dots,x_q)\): its \(i\)-th term is
the exterior product composed with \(A\) in slot \(i\) and the identity in the
other slots. It is alternating. If \(x_a=x_b\) with \(a\ne b\), every term with
\(i\notin\{a,b\}\) still has two equal entries and vanishes. The terms
\(i=a\) and \(i=b\) differ by the transposition of the slots \(a\) and \(b\),
so they cancel. The universal property of \(\bigwedge^q M\)
(`exteriorPower.alternatingMapLinearEquiv`) turns this alternating map into
the endomorphism \(D_A\). Additivity and homogeneity in \(A\) follow from
multilinearity of the exterior product in the modified slot.
`exteriorPowerDerivation_apply_ιMulti` records the displayed formula.

## Commutators

`exteriorPowerDerivation_commutator` proves
\(D_{AB-BA}=D_AD_B-D_BD_A\). Two endomorphisms of \(\bigwedge^q M\) agree
once they agree on decomposable vectors. On \(x_1\wedge\cdots\wedge x_q\),
\(D_AD_B\) is a double sum over slots \(i\) (where \(B\) acts) and \(j\) (where
\(A\) acts). The diagonal \(j=i\) gives \(\sum_i \cdots\wedge ABx_i\wedge\cdots\).
The off-diagonal part, with \(B\) in slot \(i\) and \(A\) in slot \(j\ne i\), is
the same sum as the off-diagonal part of \(D_BD_A\) after exchanging the names
\(i\) and \(j\). The difference is therefore the diagonal sum for
\(AB-BA\). With the commutator bracket on endomorphisms, `exteriorPowerLieHom q`
is \(A\mapsto D_A\) as a homomorphism of Lie algebras over \(R\).

`exteriorPower_map_comp_derivation` is naturality. If \(f\colon M\to N\)
satisfies \(fA=Bf\), then \(\bigwedge^q f\circ D_A=D_B\circ\bigwedge^q f\).
On decomposable vectors this is the identity
\(f\circ(\text{update } x \text{ at } i \text{ by } Ax_i)=
\text{update } (f\circ x) \text{ at } i \text{ by } Bf(x_i)\).

## Derivatives along curves

The remaining statements are over \(\mathbb C\), for a finite-dimensional
complex vector space \(V\), with real-variable derivatives at \(0\). Vector
valued curves are tested by linear functionals, a weak form of the derivative
condition.

`hasDerivAt_multilinear_of_weak` is the product rule. Let \(\Phi\) be a
complex multilinear form on \(V^q\). Let \(y_1(t),\dots,y_q(t)\) be curves in
\(V\) such that \(t\mapsto\mu(y_i(t))\) has derivative \(\mu(y_i')\) at \(0\)
for every linear functional \(\mu\). Then \(t\mapsto\Phi(y(t))\) has derivative
\(\sum_i\Phi(y_1(0),\dots,y_i',\dots,y_q(0))\) at \(0\). The proof passes to
coordinates in a basis of \(V\). There \(\Phi\) becomes a continuous
multilinear map on a product of coordinate spaces, the curve becomes
differentiable coordinatewise, and the chain rule applies with the derivative
of a continuous multilinear map.

`hasDerivAt_exteriorPower_map` concerns a family \(g(t)\) of endomorphisms of
\(V\) with \(g(0)=1\) such that \(t\mapsto\mu(g(t)v)\) has derivative
\(\mu(Av)\) at \(0\) for every vector \(v\) and every functional \(\mu\). Then
for every \(w\in\bigwedge^q V\) and every linear functional \(\ell\) on
\(\bigwedge^q V\), the function \(t\mapsto\ell\bigl((\bigwedge^q g(t))w\bigr)\)
has derivative \(\ell(D_Aw)\) at \(0\). Decomposable vectors span
\(\bigwedge^q V\) and both sides are linear in \(w\), so it suffices to take
\(w=x_1\wedge\cdots\wedge x_q\). Then
\((\bigwedge^q g(t))w=g(t)x_1\wedge\cdots\wedge g(t)x_q\), and the product rule
applies to the multilinear form \(\ell\circ\wedge\) with the curves
\(g(t)x_i\), which start at \(x_i\).
