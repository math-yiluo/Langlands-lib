# Directional polynomial differentiation and linear substitution

If \(b\) is a basis, the directional derivative of a polynomial in the coordinates of \(b\) is the linear combination of its partial derivatives with coefficients \(b_i^*(v)\). It is linear in the direction \(v\), and it carries a homogeneous polynomial of degree \(n\) to one of degree \(n-1\).

The linear map \(A\) acts by substitution of its coordinate polynomials. Differentiating a substituted coordinate \(X_i\) gives the \(i\)-th coordinate of \(Av\), by multiplication of the coordinate matrix by the column of \(v\). The chain rule
\[
D_v(p\circ A)=(D_{Av}p)\circ A
\]
then follows by induction on a polynomial using the sum and derivation rules. These identities apply over a field and serve to compare quadratic polynomial operators under linear changes of variables.
