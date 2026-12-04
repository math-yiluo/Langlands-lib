# The constant-input case of regularized Levi adjunction

The module `Langlands.Global.AdelicLeviRegularizedCentreZeroSize` proves the adjunction
of the Levi enveloping centre for the regularized Levi pairing when the adelic group
\(G(\mathbb A)\) has a single point. This is the degenerate case of the main theorem in
which the matrix size of the realization is zero.

Let \(G\) be connected reductive over a number field \(F\) with a maximal split torus
\(T\), relative root reflection data \(D\), a compact subgroup \(K\) in good position for
the minimal parabolic and a bijective real-linear restriction
\(X_F(P_0)\otimes\mathbb R\to X_F(T)\otimes\mathbb R\). For a set \(P\) of simple roots,
\(M\) and \(Q\) are the standard Levi and parabolic schemes, and
\(j_\infty:M(F_\infty)\to G(\mathbb A)\) is the composite of the Levi inclusion with the
infinite points. Let \(M\) be smooth of relative dimension \(d_M\) with a differential
commutator datum, \(Z(\mathfrak m)\) the centre of its enveloping algebra
(`AdelicEnvelopingCenter`) and \(z\mapsto z^*\) the adjoint `adelicCenterAdjoint`.

## Statement

`eq_regularizedLeviCentre_of_subsingleton`. Assume that \(G(\mathbb A)\) is a
subsingleton. Let \(\mu_M\) be a measure on \(M(\mathbb A)\), \(T\) a truncation parameter,
\(e:\mathbb R^n\cong X_F(Q)\otimes\mathbb R\) a real-linear isomorphism,
\(\beta:\mathbb R^n\to\mathbb R\), and \(x,x'\) complex characters of \(Q\). Let
\(z\in Z(\mathfrak m)\), and let \(\varphi,\psi,\varphi',\psi'\) satisfy
`HasLeviCentreLeftAction` for \(z\), \(\varphi\), \(\varphi'\) and for \(z^*\), \(\psi\),
\(\psi'\) along \(j_\infty\). If \(v\) and \(v'\) are values at \(\omega=0\) of the regularized
Levi pairings `HasRegularizedLeviTruncatedInnerProduct` of \((\varphi',\psi)\) and of
\((\varphi,\psi')\), for the same \(\mu_M\), \(T\), \(e\), \(\beta\), \(x\), \(x'\), then
\(v=v'\).

No automorphy, integrability or exponent hypothesis is needed in this case.

## Proof

On the constant functions of \(M(F_\infty)\), every element \(a\) of the enveloping
algebra acts by a scalar \(c(a)\), and its adjoint acts by \(\overline{c(a)}\) (a private
lemma). Nonempty words of real directional derivatives kill constants, the empty word
acts by \(1\), and the adjoint of a word is the reversed word up to sign
(`adelicEnvelopingAdjoint_word`). Since the words span the enveloping algebra, induction
over the span extends this to all of it. Since \(G(\mathbb A)\) is a point, every fibre
\(m\mapsto\varphi(j_\infty(m)x)\) is constant. Hence \(\varphi'=c(z)\varphi\) and
\(\psi'=\overline{c(z)}\psi\).

Relative truncation is linear in the input, so the twisted integrands
`leviTwistedPairingIntegrand` of \((\varphi',\psi)\) and \((\varphi,\psi')\) agree: the
first carries the factor \(c(z)\), and the second the conjugate of \(\overline{c(z)}\),
which is again \(c(z)\). The
height vanishes on the single point, so the twisted integral
`leviTwistedTruncatedInnerProduct` does not depend on \(\omega\). A meromorphic function
that agrees with a constant on a nonempty open set agrees with it on its domain
(`IsMeromorphicInCoordinatesOn.eqOn_of_eqOn_open`). So both continued values at \(0\)
equal the common constant integral.
