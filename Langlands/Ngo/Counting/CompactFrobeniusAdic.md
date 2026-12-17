# The adic model and geometric Frobenius

Let \(a:X\to\operatorname{Spec} k\) be separated of finite type over a finite
field, let \(\ell\) be a prime different from the characteristic, and put
\(x:\operatorname{Spec}\bar k\to\operatorname{Spec} k\). Let \(U\) be the
unit adic sheaf on \(X\), supplied with a proof that it is lisse. For \(i\in
\mathbb Z\), write \(A\) for `WeilComplex.lowerShriekHomologyAdicOfLisse`
applied to this proof and \(i\). This is the adic sheaf on the point
representing \(\mathcal H^i(Ra_!U)\).

`FrobeniusComparison.adic_globalSections_comparison` gives a
\(\overline{\mathbb Q}_\ell\)-linear equivalence
\[
  b:\Gamma(\operatorname{Spec}\bar k,x^*A)
       \;\simeq\; H_c^i(X_{\bar k},\overline{\mathbb Q}_\ell)
\]
with \(b(\sigma v)=\operatorname{Frob}(b(v))\). Here \(\sigma\) acts by
`galoisGlobalSections` for `geometricFrobeniusField k`, and the right
side uses `frobeniusEnd` for the compactly supported cohomology of
`WeilSheaf.adicConstant`. The comparison concerns the full operators.

## Transport to a geometric stalk

For a scheme \(Y/k\) let \(p:Y_{\bar k}\to Y\) be the projection and \(g\)
its geometric Galois Frobenius. Suppose a Weil sheaf \(F\) is identified
with \(p^*H\) compatibly with the canonical Weil structure. Take a geometric
point \(s\) satisfying \(g\circ s=s\circ\sigma\), with \(p\circ s=y\)
and \(y\circ\sigma=y\). Pulling the inverse identification back along
\(s\) induces an isomorphism
\(\Gamma(\operatorname{Spec}\bar k,y^*H)\to F_s\).

`galois_stalk_of_iso` applies `globalSectionsTransport_comm_of_upperStar`
to \(p\), with \(g\) on the geometric fibre and the identity on \(Y\).
Compatibility of the Weil structure supplies the required commuting
square for the first power of Frobenius. On the model side, transport
for the identity pullback becomes `galoisGlobalSections`. On the other
side, `stalkAt_frobenius_hom_eq_globalSectionsTransport` identifies
transport with the stalk automorphism. The equality between the two
descriptions of geometric Frobenius on \(\operatorname{Spec}\bar k\)
aligns their squares. `intertwines_of_comm` applies `toModuleCat` to
the resulting equality and evaluates it at a vector. The private
predicate `Intertwines` records the resulting existence statement and
`Intertwines.trans` composes it with a Frobenius module equivalence.

## From the point to compact support

For \(Y=\operatorname{Spec} k\), take \(s\) inverse to the second
projection \(Y_{\bar k}\to\operatorname{Spec}\bar k\), which is a base
change of the identity. The pullback condition gives \(p\circ s=x\).
Cancelling the second projection proves the Frobenius square by
semilinearity of \(g\). For the geometric pullback of a lisse \(H\), the
canonical carrier identification satisfies the required compatibility.
Since \(s\) is an isomorphism, `nonempty_equiv_globalSections_stalkAt`
identifies global sections with the stalk as Frobenius modules.
`galois_globalSections` composes with the inverse of this equivalence.

Finally, `adicConstantIsoGeometricFiberPullbackUnit` identifies the constant
Weil sheaf with the geometric pullback of \(U\). Passing through
`toComplex`, `derivedLowerShriek` and `homologySheaf i`, then using
`homologySheafDerivedLowerShriekGeometricFiberPullbackIso`, identifies
the resulting Weil sheaf on the point with the geometric pullback of
\(A\). Apply `galois_globalSections` to \(A\) and use
`globalSectionsEquivOfIso` in the reverse direction. The target is
compactly supported cohomology by definition.

The transport argument adapts the calculation preceding the trace in
`WeilSheaf.traceFunction_eq_trace_galoisGlobalSections_of_iso` and the
linearization in `WeilCoefficients.nonempty_equiv_frobeniusModule` from
`weil-conjectures` at `a25955cde4f85f67bef3149a6efc3efe20c22132`.
