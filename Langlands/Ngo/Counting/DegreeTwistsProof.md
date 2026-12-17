# Geometric twists over a finite extension

`Langlands.Ngo.Counting.degreeTwists` proves `DegreeTwistsStatement`.
Let the commutative group scheme \(G\) act on \(X\) over a finite field
\(k\), with both schemes locally of finite type. For a finite extension
\(E/k\) of degree \(n\), write \(b:\operatorname{Spec}E\to\operatorname{Spec}k\)
for the base map. We compare twists of the pulled-back action over \(E\)
with twists for the \(n\)-th power of geometric Frobenius over \(k\).

## The point maps

Since \(E/k\) is algebraic, \(\bar E\) is also an algebraic closure of
\(k\). Choose \(s:\bar E\simeq_k\bar k\) by `IsAlgClosure.equiv`.
The map \(j=\operatorname{Spec}(s)\) identifies the test spectrum over
\(k\) with the test spectrum over \(E\) viewed over \(k\). For any
\(k\)-scheme \(Y\), `points` applies the pullback adjunction and then
precomposes with \(j\). Thus the bijection is
\[
  Y_E(\bar E)\longrightarrow Y(\bar k),\qquad
  y\longmapsto \operatorname{pr}_Y\circ y\circ j.
\]
For \(Y=G\) this is a group isomorphism \(f\) by `baseChangePointsEquiv`
and `MonObj.comp_mul`. Denote the bijection for \(X\) by \(r\).

`Lie.pullAction` defines the action over \(E\) by the product comparison
of the pullback functor followed by the pullback of the action morphism.
`Lie.pullAction_apply` identifies evaluation under the adjunction.
Naturality of the original action under \(j\) then gives
\(r(p\cdot x)=f(p)\cdot r(x)\).

## Frobenius and stabilizers

Write \(F_L\) for geometric Frobenius on \(\bar L\). The lemma `frobenius`
uses `LatticeQuotient.frob_iter` to express the iterate on points by a
single precomposition. By contravariance of spectra the required field
identity is \(s(F_E z)=F_k^n(s z)\). Apply \(s^{-1}\) and use the
characterization of \(F_E z\) as the unique \(\#E\)-th root of \(z\).
Indeed, `Module.natCard_eq_pow_finrank` and `LatticeQuotient.frob_pow` give
\[
  \bigl(s^{-1}(F_k^n(s z))\bigr)^{\#E}
  = s^{-1}\bigl((F_k^n(s z))^{(\#k)^n}\bigr) = z.
\]
This applies to both point maps. For the group, `MulAut.toPerm` preserves
powers and identifies the underlying permutation with the point action.

For \(x\in X_E(\bar E)\), `ActionStabilizer.pullback_fibre` identifies
its stabilizer with the fibre of the original stabilizer projection over
\(\operatorname{pr}_X\circ x\), compatibly with projection to
\(\operatorname{Spec}\bar E\). Precomposing that point with \(j\) gives
\(r(x)\). The lemma `fibre` compares the two pullbacks by the isomorphism
induced by \(j^{-1}\). Thus quasi-compactness at \(r(x)\) passes through
both isomorphisms to the stabilizer projection at \(x\).

## The groupoid equivalence

Apply `freeQuotient` to \(f\) and \(r\) with target Frobenius powers
\(\sigma^n,\tau^n\) on group and space. Both maps are surjective. If
\(r(x)=r(y)\), then \(x=y\) and the identity is the unique element of
\(\ker f\) carrying \(x\) to \(y\). This verifies the fibre hypothesis.
The resulting equivalence sends \((x,p)\) to \((r(x),f(p))\) and each
arrow labelled by \(h\) to the arrow labelled by \(f(h)\).
