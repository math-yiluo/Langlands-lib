# Testing integrality on the overlap of discs

Let \(A\to B\) be a map of commutative rings. Write
\(D=B[[t]]\otimes_{A[[t]]} B[[t]]\) and let \(a,b\) be the two inclusions
of factors. Write \(t\) also for their common value on the variable.
In descent for loops, a test on coefficient rings gives information about
series over \(D\). The following ring calculations recover information about
the ordinary overlap \(\operatorname{Spec} D\) from that test.

`exists_discOverlap_map` constructs \(w:D\to D[[X]]\) by applying the
restrictions of \(a,b\) to \(B\) coefficientwise and sending \(t\) to \(X\).
The resulting homomorphisms agree on \(A[[t]]\) by equality of coefficients.
For either inclusion, removing all terms of positive degree changes the
original series by a multiple of \(t\). Thus the constant coefficient of
\(w\), followed by reduction modulo \(t\), is the quotient map on both
factors and hence on \(D\).

Consequently \(X\mid w(x)\) forces \(t\mid x\). Writing \(x=ty\) and
cancelling \(X\) in the power series ring gives the inductive step for
\(X^n\mid w(x)\Rightarrow t^n\mid x\). This argument requires no
separatedness of the tensor product.

`exists_of_discOverlap_integral` uses only this implication and \(w(t)=X\),
so is stated for a general ring \(T\) with these properties. Suppose an
element \(x\in T[1/t]\) maps to a power series \(s\) under an extension of
\(w\) to Laurent series. Write \(x t^n=a\) in the localization with \(a\)
coming from \(T\). Injectivity of the power series inclusion gives
\(w(a)=X^n s\) in \(T[[X]]\). Hence \(a=t^n y\) in \(T\), and cancelling the
unit \(t^n\) in the localization shows that \(y\) maps to \(x\).
