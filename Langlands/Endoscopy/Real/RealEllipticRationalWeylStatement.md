# Real representatives of fixed elliptic Weyl classes

Let \(e\) be a marked real chart with signs \(s\) and \(E\) its complex
extension. Write \(T_c\) for the compact rotations in \(e\) and \(T\) for the
complex rotations in \(E\). `RealEllipticRationalWeylStatement` asks that
every real orthogonal transformation normalizing \(T_c\) extend to a complex
orthogonal transformation normalizing \(T\). Here `ExtendsReal` means
agreement on every real vector. This is a scalar extension problem for the
ordinary normalizer, without a determinant restriction.

The module proves the following descent facts. For a complex isometry,
commuting with conjugation is equivalent to the existence of a real form of
its action. For the forward implication restrict to fixed vectors and use
injectivity to see that preimages of fixed vectors are fixed. In the other
direction decompose a vector into real and imaginary parts. The matrices of
the two actions on the standard bases agree after extending scalars, so the
determinant-one conditions agree.

For a signed order \(w\), write \(N_w\) for its lift, \(R(a)\) for complex
rotation, and \(\sigma a=\overline a^{-1}\). `lift_real_iff` proves
\[
 N_wR(a)\text{ admits a real form}\quad\Longleftrightarrow\quad
 w^*s=s\quad\text{and}\quad a\in(S^1)^{m+1}.
\]
Indeed, the conjugation cocycle in the chart is
\((w^*s/s)(\sigma a/a)\). Triviality forces the sign tuple to equal
\(a/\sigma a\), positive on each coordinate. The remaining condition
\(\sigma a=a\) says exactly that each coordinate has norm one. Conversely
these conditions trivialize the cocycle.

`HasOrder` relates a real isometry \(n\) to \(w\) by requiring its extension
to be \(N_wR(a)\) for a compact \(a\). `order_coset` shows that each nonempty
fiber is a single right coset of \(T_c\). `order_rotate` computes the action
on compact rotations. Given a real twisted element \(\delta\) realizing
\(u\in(S^1)^{m+1}\), `Chart.FixedReal` requires \(n\) to normalize \(T_c\)
and \(n^{-1}\delta n\delta^{-1}\in T_c\). The module proves that every
representative of a signed order satisfies these conditions. Conjugation by
it changes the twisted coordinate to \(w^*u/(a/\theta a)\), where \(\theta\)
inverts the last coordinate. Conversely, if a fixed real representative
extends to a complex normalizer, its class modulo \(T\) is fixed by the last
exchange. To see this, move the rotation part of \(\delta\) across the
normalizer using its action on \(T\).

Assuming `RealEllipticWeylStatement`, `order_iff` identifies the signed
orders attained by real special isometries with the stabilizer of \(s\).
Assuming also `RealEllipticRationalWeylStatement`, `fixed_signs` says that
a real special isometry represents a fixed class exactly when it has a unique
such signed order. It applies complex uniqueness followed by the norm test.

This specializes the fixed real Weyl group in Kaletha–Mezo,
[§6.9, p. 70, formula (6.9.2)](https://arxiv.org/abs/2605.06922v1),
to the even orthogonal case of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[Appendix E.1](https://arxiv.org/abs/2410.13504v3). The sign test and
normalizer formulation come from the signed plane coordinates.
