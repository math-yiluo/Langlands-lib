# Arthur's two multipliers for a graded reflection

AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, §A.6, p. 151, decompose a
normalized Weyl intertwiner into a normalized integral between two
parabolics with the same Levi followed by a scalar times left translation.
`ArthurMultipliersStatement` specializes the two scalars to the two
grades of `DiagramNormalization` and gives an entire denominator for
use in compact coordinates. The normalization of the Weyl operator
is that of §1.7, pp. 25–26, as used in Theorem 6.5.1, Steps 3–4.

Write \(U\) for the Weil–Deligne pair induced to the base field from
`mixedPair X Y`. Before induction it is obtained from the tensor of the
Artin representation associated to \(X\) and the dual of \(Y\).
Write \(V\) for the base-field pair of the pure grade \(T\).
Both use the same additive character and self-dual measure on the base
field. The character of the twist has weights one and two on these
grades, respectively. In the notation of the module,

\[
\begin{aligned}
H(s)&=\gamma_A(s,U)\,\gamma_A(2s,V) &&\text{(`twoGrades`)},\\
E(s)&=\epsilon(1/2+s,U)\,\epsilon(1/2+2s,V)
  &&\text{(`halfValue`)} .
\end{aligned}
\]

Here \(\gamma_A\) is the modified gamma factor. `Tower.epsilon`
includes the monodromy correction. In particular the argument of the
second epsilon factor is obtained by shifting the half by \(2s\).

For the inversion fields \(I\) of the chosen lift, set
\(\lambda=\mathrm{weylLambda}(\mu,I)\). The multiplier of the raw
same-Levi integral is `arthurSameLevi` \(a=H/E\), while `arthurLeft`
\(k=\lambda^{-1} E\) multiplies left translation. The statement asserts
that the Weyl multiplier `gradedMultiplier` \(r\) satisfies \(r=ka\)
pointwise, and that \(k\) is entire and nowhere zero. It also asserts
the existence of entire \(D,P,Q\), all nonzero at some common point,
with

\[
 r(s)=P(s)/D(s), \qquad a(s)=Q(s)/D(s)
\]

for every \(s\). These are equalities of the functions defined using
Lean's total division. At zeros of \(D\) they make no assertion about
the values of meromorphic continuations. The denominator assertion
comes from the Euler determinants for \(U,V\) and the entire epsilon
units. It requires no regularity assumption at one. The identification
of the two grades with an adjoint action and continuation of the raw
integrals are separate from this scalar statement.
