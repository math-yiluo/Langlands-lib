# Joint smoothness of bounded linear images

`Langlands.Analysis.boundedLinearImageSmoothFamily` proves
`Langlands.Analysis.BoundedLinearImageSmoothFamilyStatement` for every finite
differentiability order and with independent universes for the four normed spaces.

Write \(A(x)f = T(f)(x)\) on \(U\). The order-zero bound makes \(A(x)\) a
continuous linear map. It also gives a uniform bound near each point of \(U\).
To prove joint continuity at \((x,f)\), split the difference at \((y,g)\) into
\(T(g-f)(y)\) and \(T(f)(y)-T(f)(x)\). The local bound controls the first term,
and continuity of \(T(f)\) controls the second.

The induction proves joint \(C^n\) regularity of evaluation together with
operator-norm \(C^m\) regularity of \(A\) for each \(m<n\). The derivative map
sends \(f\) to \(x\mapsto D(T(f))(x)\) on \(U\) and to zero outside \(U\).
This map is linear and inherits the bounds with the order shifted by one.
Write \(B(x)f=D(T(f))(x)\) for its evaluation on \(U\).

On a ball in \(U\) where \(\|B(y)-L\|\le C\), the mean-value estimate applied
to \(y\mapsto A(y)f-L(f)(y)\) bounds its increment by
\(C\|f\|\|y-x\|\). Taking the operator norm gives
\[
\|A(y)-A(x)-L^{\mathrm{flip}}(y-x)\|\le C\|y-x\|.
\]
With \(L=0\) the estimate gives continuity of \(A\). With \(L=B(x)\) and
operator-norm continuity of \(B\) from the induction hypothesis, it gives the
Fréchet derivative \(B(x)^{\mathrm{flip}}\). The induction hypothesis also
supplies the regularity of this derivative at the orders required for \(A\).

The joint derivative of evaluation at \((x,f)\) sends \((\xi,h)\) to
\(B(x)f(\xi)+A(x)h\). Its remainder is the slice remainder of \(T(f)\) plus
\((A(y)-A(x))(g-f)\). Continuity of \(A\) makes the second term little-o of the
product-space increment. The induction hypothesis for joint evaluation of the
derivative map and the operator-norm regularity of \(A\) give the required
smoothness of the joint derivative.

The induction uses an isometric universe lift of \(F\) so that replacing the
codomain by `M →L[ℝ] F` stays in the same universe. Composing with
\((x,a)\mapsto(x,u(a))\) gives the family result. For fixed \(x\) the parameter
derivative formula follows from commutation of iterated Fréchet derivatives
with the continuous linear map \(A(x)\).

This calculus argument formalizes the smooth-family step used in Wallach,
*Real Reductive Groups I* (1988), Theorem 7.4.10, printed pp. 249–250, when
applying the compact Cartan regularity theorem 7.4.6, printed p. 247.
