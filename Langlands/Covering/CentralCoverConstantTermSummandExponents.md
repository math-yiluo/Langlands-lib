# The exponents of covering constant-term summands

`CoverConstantTermSplitComponentFinitenessStatement` states the finite span property for a covering version of the constant-term exponents of Bernstein–Lapid, §6.2. For the constant term of an inducing automorphic function along the radical of an inner parabolic, the translates by the preimage of that parabolic's positive split component should span a finite-dimensional vector space.

The theorem `ConstantTermSummand.cover_exists_annihilation_exp` uses this finiteness as a hypothesis. The chosen lift of a positive torus point of the target Levi commutes with all lifts of target Levi points. Its lifted Weyl conjugate projects to the positive split component of the inner source Levi. The finite-dimensional span of the translates is stable under translation by the lifted Weyl conjugate and its inverse. The resulting invertible endomorphism supplies a polynomial \(D\) with \(D(0)\ne0\) annihilating the inner constant term. Rational invariance of the inducing function and compactness of the inner radical quotient give continuity and radical invariance of the constant term.

At each parameter for which the intertwining integrands are integrable and the rational coset sum is summable at every point of the covering, the covering translation-polynomial identity annihilates the twisted summand. In the notation of `ConstantTermSummand.coverTerm`, its polynomial has roots

\[
 \kappa\, r\,
 \exp\big(\langle\lambda,H_P(x_w)-H_P(y_0)\rangle\big),
 \qquad r\in\operatorname{roots}(D),
\]

with multiplicities. Here \(x_w\) is the summand's torus point in the source parabolic and \(y_0=l(c(\tau'(t)))\), where \(t\) is the positive torus point and \(c\colon M'\to M\) defines the negative target twist. The source twist contributes \(H_P(x_w)\) by restriction of characters, and the negative target twist contributes \(-H_P(y_0)\) by the height identity for the parameter defined by \(c\). When \(c\) comes from conjugation by the distinguished Weyl representative, \(y_0\) is the point for the distinguished term, as in the difference equation of Bernstein–Lapid, §8.5.
