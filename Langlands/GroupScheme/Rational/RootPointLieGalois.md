# Galois transport of the root-point Lie comparisons

Let \(K/k\) be a field extension, \(\sigma\) a \(k\)-automorphism of \(K\), and
\(i:T\to G\) a homomorphism over \(k\), with \(T\) commutative and \(G\) affine.
Write \(i_K\) for the base-changed homomorphism, and use coefficient conjugation
on the points, Lie vectors and characters over \(K\).

`galoisDualNumberTestMap` turns a \(K\)-linear coefficient test
\(f:K[\epsilon]\to A\) into a test into the algebra with scalar map
\(c\mapsto\sigma(c)\cdot1\). Its underlying ring map is \(f\) composed with
coefficient conjugation on the dual numbers. This conjugation fixes \(1+\epsilon\).

`IsTorusCommutatorTangent.galois` transports the [commutator condition](RootPointLieTorusCommutator.md)
with its subgroup modulus. On an affine test, the character value condition for
\(\sigma a\) becomes the condition for \(a\) on the twisted algebra. The affine
base-change point equivalence compares the evaluations of \(v\) and \(\sigma v\),
and of \(X\) and \(\sigma X\), on those two tests. It carries the whole commutator
discrepancy on one test to that on the other. Membership in the original modulus
on the twisted test is precisely membership in the transported modulus.

## Consequences for split tori

`galois_mem_weightSpace` transports the conjugation weight space by semilinear
base change. When \(T_K\) is split and \(\sigma a\ne 0\),
`IsTorusCommutatorTangent.galois_eq_of_bot` identifies the conjugate tangent by
uniqueness with the trivial modulus. For smooth \(G_K\), `rootPointLieEquiv_galois`
applies this to the point-to-Lie maps of \(a\) and \(\sigma a\), assuming both
characters are nonzero and have no higher roots. It takes the point of \(U_a(K)\)
and the membership of its conjugate in \(U_{\sigma a}(K)\).

`IsTorusCommutatorTangent.galois_double` uses transport of the root subgroup and
additivity on characters to send the modulus \(U_{2a}\) to \(U_{2\sigma a}\).
`IsTorusCommutatorTangent.galois_eq_of_double` then identifies the two tangents
of weights \(a\) and \(\sigma a\) by weight-space uniqueness, assuming smooth
\(G_K\), split \(T_K\), nonzero \(\sigma a\), and no higher roots for \(2\sigma a\).
This applies to the quotient point-to-Lie tangents once their commutator conditions
have been established.
