# Proof of the twisted Iwasawa change of variables

`Langlands.Stabilization.Local.TwistedIwasawa.twistedIwasawa` proves
`TwistedIwasawa.Statement` over a nonarchimedean local field \(F\) of
characteristic zero. In the section formula of Waldspurger,
*La formule des traces locale tordue*, arXiv 1205.1100v2, §2.5 (3),
p. 37, write \(g\gamma=\gamma' g'\). Taking \(g=x\), \(\gamma'=j(m)\)
and \(g'=uk\) gives the following map in the rational chart with
ambient twist \(\alpha\).
\[
  T(m,u,k)=x^{-1}j(m)\alpha(uk).
\]
The theorem gives the change of variables used to integrate this formula.

## A rational conjugating element

By `FiniteGeometricOuterOrder.inner_power`, some power \(\alpha^n\)
with \(n>0\) becomes conjugation by a point \(t\) over the algebraic
closure. The Galois orbit of \(t\) is finite.
Indeed, the values at \(t\) of finitely many generators of the affine
coordinate ring generate a finite field extension. Galois elements
inducing the same embedding of this extension have the same action on
the point.

By naturality of the Galois action, each conjugate of \(t\) implements
the same automorphism. Any two conjugates therefore commute, since one
acts by conjugation on the other just as that other acts on itself.
`orbit_product` multiplies the distinct orbit elements using
`Multiset.noncommProd`. Galois elements permute the factors and the
conjugation homomorphism sends their product to the common automorphism
raised to the cardinality \(r\) of the orbit. The orbit contains \(t\),
so \(r>0\). Since \(F\) has characteristic zero, its algebraic closure
is Galois over \(F\). By `mem_range_extend_iff_algebraic` the fixed
product descends to a rational point \(z\). Injectivity and naturality
of scalar extension now give \(\alpha^{nr}(g)=zgz^{-1}\) on \(G(F)\).

## Haar measure and the chart

`rationalHaar_isMulRightInvariant` supplies right invariance of Haar
measure on the connected reductive group. Thus conjugation by \(z\)
preserves Haar measure. In `measurePreserving_of_iterate_inner`, the
positive scalar by which the twist rescales Haar measure has a positive
power equal to one, so it is one. This argument applies both to
\(\alpha\) and to the Levi twist \(\beta\).

Precompose \(T\) with
\((m,u,k)\mapsto(\beta(m),u,k)\), which preserves the product measure.
The right action identity \(j(\beta(m))=j(1)\alpha(i(m))\) makes the
composite
\[
  T(\beta(m),u,k)=x^{-1}j(1)\,\alpha(i(m)uk).
\]
By `SourceRestriction.iwasawa` the ordinary map \((m,u,k)\mapsto i(m)uk\)
pushes \(dm\,du\,dk\) to \(dg\). Both \(\alpha\) and left translation
by \(x^{-1}j(1)\) preserve \(dg\). Hence \(T_*(dm\,du\,dk)=dg\) for
arbitrary \(j(1)\), without requiring \(\alpha(K)=K\).
