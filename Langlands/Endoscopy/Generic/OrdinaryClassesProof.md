# Differentiating ordinary endoscopic diagrams

`ordinaryClasses` proves `OrdinaryClassesStatement` over a field \(F\)
with algebraically closed extension \(K\). Its two conclusions concern
different parts of the diagram \(y \to z \leftarrow x\).

## Stable conjugacy on the inner side

For the inner identification, take the algebraic isomorphism inducing the
specified point map \(\psi:G(K)\to S(K)\). Write \(L\) for its invertible
differential in scalar extension coordinates. On the torus in a diagram,
the map to \(S\) agrees on points with the twist followed by conjugation
by the image \(c\) of the lift. The torus is smooth, so its base change
is reduced. `lieKernelMapLinear_targetMapLinear_eq` differentiates this
identity. Evaluation on the chart tangent gives
\(z=\operatorname{Ad}(c)Lx\) over \(K\). For a second diagram write
\(z'=\operatorname{Ad}(b)Lx'\). Equivariance of \(L\) takes a conjugator
\(g\) from \(x\) to \(x'\) to \(b\psi(g)c^{-1}\) from \(z\) to \(z'\).
Conversely a conjugator \(h\) gives \(\psi^{-1}(b^{-1}hc)\), using
injectivity of \(L\).

## Pinned coordinates on the admissible side

Only `C.ImageAt y z` is needed here, even when no \(x\) exists.
For an admissible identification \(r\) of the chart tori, choose the
two conjugating isomorphisms \(f,e\) from the pinned tori to the chart
tori over \(K\). The composite \(a=e^{-1}r_K f\) induces \(\ell\) by the
cocharacter equation in admissibility. Apply \(d(f^{-1})\) to the base
change of the chart tangent of \(y\), giving \(t\). The differential of
\(f\) takes it back to that chart tangent. The equality \(ea=r_K f\)
and the chart point condition give the corresponding equality for
\(de(da(t))\). The differential formula for each conjugating isomorphism
then identifies the two rational vectors with conjugates of the pinned
toral vectors. Commuting the base change equivalence with the adjoint
action and inverting the conjugators gives both `OnPin` assertions.
