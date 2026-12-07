# Independence of the order in finite similitude volumes

`Langlands.Global.SimilitudeCongruenceVolumeOrderIndependenceStatement` concerns a
finite-dimensional nonzero \(\mathbb Q\)-algebra \(B\), a \(\mathbb Q\)-linear involution
\(\sigma\), and a Haar measure \(\mu_f\) on the finite adelic similitude group
\(I(\mathbb A_f)\). The multiplier takes values in the units of the scalar algebra.
Each order \(\Lambda_i\) is a subring with finitely generated additive group whose
\(\mathbb Q\)-span is \(B\).

For two such orders there is a positive integer \(N_0\) such that at every positive
level \(N\) divisible by \(N_0\),

\[
\mu_f(K_N(\Lambda_1))^2\,|\det\operatorname{Gram}(L_N(\Lambda_1))|
=
\mu_f(K_N(\Lambda_2))^2\,|\det\operatorname{Gram}(L_N(\Lambda_2))|.
\]

Here `congruencePoints` gives \(K_N(\Lambda)\), the similitudes \(g\) with both
\(g-1\) and \(g^{-1}-1\) in the finite adelic completion of \(N\Lambda\).
`congruenceLieLattice` gives \(L_N(\Lambda)=N\Lambda\cap\mathfrak i\), where
\(\mathfrak i=\{X:X+\sigma X\in\mathbb Q\cdot 1\}\). The equality quantifies over
all \(\mathbb Z\)-bases of the two lattices. `traceGramDet` is the Gram determinant
for the pairing \((X,Y)\mapsto \operatorname{tr}_{\mathbb Q}(L_{XY})\), the regular
trace of left multiplication by \(XY\). The formula allows arbitrary orders and
arbitrary kinds of involution.

The order comparison uses the local density calculation for the finite
compatibility condition (F) in §4.2 of the note on Tamagawa measures and inner
twisting. At primes where the completed orders differ, the local exponential-volume
lemma compares both congruence measures with additive Lie-lattice volumes at
sufficiently deep levels. The local density factors cancel.
[Tamagawa measures, covolumes of centralizers and invariance under inner twisting](../../notes/automorphic/tamagawa-measures-inner-twisting.md#42-the-class-of-centralizers)

The Gram matrix uses the integral lattice \(L_N(\Lambda)=N\Lambda\cap\mathfrak i\)
inside \(B\). The quotient \(N\Lambda/L_N(\Lambda)\) is finitely generated and
torsion-free since it embeds in the rational vector space \(B/\mathfrak i\).
Hence \(L_N(\Lambda)\) is a direct summand of \(N\Lambda\). It spans \(\mathfrak i\)
by clearing denominators. Extending the direct sum to \(\mathbf Q_p\) identifies
\(L_N(\Lambda)\otimes_{\mathbf Z}\mathbf Z_p\) with
\(\mathfrak i_p\cap N\Lambda_p\).

Let \(C\) express the second integral basis in the first. The second-to-first
local lattice volume ratio is \(\lvert\det C\rvert_p\), and the ratio of the
finite congruence volumes is the product of these local ratios. The product
formula gives \(\prod_p\lvert\det C\rvert_p=\lvert\det C\rvert_\infty^{-1}\).
The second Gram determinant is \((\det C)^2\) times the first, which gives the
displayed equality.

The same congruence sets, Lie lattices and Gram determinants occur in
`Langlands.Global.AreTraceCompatible`. The order comparison lets the finite
condition there use one common order when a finite adelic conjugation transports
the congruence data of a different order.
