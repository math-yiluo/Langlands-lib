# The covering Jordan test in adèlic coordinates

This is the covering counterpart of `ordinaryJordanAdeleTest`. Write $\tau$ for the rational splitting followed by passage to the quotient by the split centre and $W$ for `jordanLiftShear`. The map `jordanCoverOrbit` sends $(x,k)$ to the conjugate of $\tau(aI)W(x)$ by any lift of $k$, with the inverse on the left. It is continuous by joint continuity of lifted conjugation and projects to `jordanAdeleOrbit`. Consequently `coverJordanAdeleTest`, the pullback of a test along this map, is continuous and compactly supported whenever the original test is.

For an idèle $t$, choose a lift $y$ of the section $S(t)$ before taking the quotient. The commutator $[\sigma(aI),y]$ is central and equals the inclusion of the coefficient $b_a(t)$ from `jordanIdeleSymbol`. Thus conjugation of the rational scalar by $y$ multiplies its lift by this coefficient. Conjugation of the rational shear gives $W(t)$ by the section identity. Passing to the quotient and conjugating by a lift of $k$ leaves the coefficient unchanged. For an anti-genuine test $f$, `coverJordanAdeleTest_idele` therefore gives
\[
 f\bigl(\widetilde{S(t)k}^{-1}\tau(aI\,U(1))\widetilde{S(t)k}\bigr)
   = \chi_a(t)\,\texttt{coverJordanAdeleTest}(C,f,a)(t,k),
\]
where $\chi_a=\varepsilon(b_a)^{-1}$. This equality includes nonpower scalars.

The module also proves goodness before taking the quotient for $a$ an $n$th power. In this case the scalar lift is central. The projection of any element centralizing the projected Jordan element commutes with $U(1)$ and hence with $U(1/n)$ by commutativity of the Jordan centralizer. The commutator upstairs with the rational lift of $U(1/n)$ lies in the central kernel killed by $n$. The element thus commutes with the $n$th power of that lift, which is the rational lift of $U(1)$. This argument uses only the shear law and the cover geometry.
