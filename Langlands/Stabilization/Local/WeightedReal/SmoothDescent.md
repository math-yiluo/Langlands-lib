# Descent of the compact-type formula to smooth tests

`SmoothDescentStatement` derives the smooth-test extension of a descent
sum under explicit hypotheses on the normalized maps and the Levi terms.
Its source is the induced weighted-character identity of Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. I,
V.1.2, p. 471, used there to reduce estimates to the elliptic case.

## Twisted action and weights

Let \(G\) be a Hausdorff second countable real Lie group with Borel Haar
measure \(\mu\), \(X\) a twisted space, \(\delta\in X\), and \(\pi\) an
omega representation whose ordinary Hilbert representation is admissible
for a compact subgroup \(K\). Use the chart at \(\delta\) and denote the
integrated action by
\[
 U(f)=\left(\int_G f(g)\pi_{\mathrm{ord}}(g)\,d\mu(g)\right)\pi(\delta).
\]
Use the test topology `testTopology` on compactly supported smooth tests
and let \(T\) be the left \(K\)-finite tests. Choose a representation of
\(K\) on the finite vectors \(F\), an `IsBlockFamily` \(p_i\) there, and
bounded extensions \(\ell_i\) of the projections to their ranges \(H_i\).
Write \(e_i:H_i\to\pi_{\mathrm{ord}}.\mathrm{Space}\) for inclusion.

Use the root data and corrected chamber maps of `FaceDescentStatement`.
In detail, let \(b\subseteq a\) be Levi spaces for a root set \(R\) in a
finite-dimensional real inner product space. Each correcting root
\(\alpha\in A\subseteq R\) is nonzero on \(a\) and has an opposite pair
of scalar factors. On each type take unitary chamber maps \(N_{i,S}\)
with real analytic orbits and `RankOneTransitions`. At the fine base
\(x\in a^*\), suppose the coarse maps \(M_{i,Q}\) agree with
\(N_{i,S}(x+\operatorname{extendParam}(\Lambda))\) up to a fixed unitary
identification of targets whenever \(Q\subseteq S\) are coarse and fine
chambers. Let \(W_i\) be the coarse `continuedWeight` at zero, keeping the
correcting roots nonzero on \(b\) and translating their factors by
\(\mathrm i x(\alpha_a)\).

For a generic offset in \(a\cap b^\perp\) let \(q_L\) denote the face
selected by `descentSection` and let \(d_L\) denote `dDescent` for \(b\),
the central space \(z\), \(a\) and \(L\). This is the measure factor of
\(a\cap b^\perp\) and \(a\cap L^\perp\) in \(a\cap z^\perp\).
The face matrices \(V_{L,i}\) are `leviBlockWeight` at \(x\), using the
roots and correcting factors in the Levi root subsystem of \(q_L\).

## Hypotheses on the contributing Levi terms

Take linear forms \(J_L\) on the smooth tests. For each
\(L\in\mathrm{leviSpaces}(R,a)\) with \(d_L\ne0\), require continuity of
\(J_L\) and `HasFaceModel` for \(V_{L,i},U,J_L\) on \(T\). This means
there is a fixed compact second countable Borel probability space \(Y\),
a separable complex Hilbert space \(Z\), bounded maps \(j\) to
\(L^2(Y,Z)\) and \(r\) back with \(rj=1\), and a linear weight on a
subspace of \(Z\) with graph closed in \(Z\times Z\). On each type the
weight acts fibrewise under \(j\) as \(V_{L,i}\), in the sense of
`ActsFibrewise`. For each \(f\in T\), \(jU(f)r\) has a continuous kernel
whose integrated diagonal, followed by the fibre weight, is defined on
all of \(Z\) and is trace class with trace \(J_L(f)\).

## Conclusion

The linear form \(S=\sum_{L\in\mathrm{leviSpaces}(R,a)} d_L J_L\) is
continuous. For \(f\in T\), the unordered sum satisfies
\[
 \sum_i \operatorname{tr}_{H_i}(W_i\ell_i U(f)e_i)=S(f).
\]
Any continuous linear form given by this block sum on \(T\) therefore
satisfies the descent formula on **all** smooth compactly supported tests.
The existence of the normalized group intertwiners, the compact models
for induction in stages, and the identification and continuity of the
Levi terms on the chosen constant terms are left to the application.
