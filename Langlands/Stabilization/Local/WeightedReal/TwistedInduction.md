# Twisted action on normalized parabolic induction

Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2,
§2.5 (3), defines the twisted action used in §2.7 for weighted characters.
See also Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. I, V.1.2. `TwistedInductionStatement` gives a compact
picture version under explicit compatibility assumptions.

Let \(G\) be a real reductive group with maximal compact subgroup \(K\),
parabolic pair \(P\), inducing subgroup \(S\), a Hilbert representation
\(\sigma\) of the zero Levi and a complex split exponent \(\nu\).
Write \(\rho\) for `P.inducingRep σ ν`, including the half modulus,
and \(\pi\) for `P.normalizedInduction σ ν`. Let \(\omega\) be a continuous
unitary character. Choose a point \(\delta\) of a topological twisted space
and write \(\theta=\operatorname{Ad}(\delta)\).
`CompatibleInductionTwist` requires that \(\theta\) carry \(K\) and \(S\)
onto themselves and that a complex linear isometric equivalence \(U\)
of the coefficient space satisfy
\[
  \rho(\theta s)U=\omega(s)U\rho(s) \qquad (s\in S).
\]

There exists a `TwistedAction` on \(\pi\), that is, a family of invertible
bounded linear operators with
\[
  \tilde\pi(g\gamma)=\pi(g)\tilde\pi(\gamma),\qquad
  \tilde\pi(\gamma g)=\omega(g)\tilde\pi(\gamma)\pi(g).
\]
`TwistedAction.toOmega` packages these operators with \(\pi\).
The operator at \(\delta\) is an isometry. It sends each continuous
covariant compact picture vector to another such vector, whose extension
\(F'\) to \(G\) is related to the original extension \(F\) by
\[
  F'(\theta g)=\omega(g)^{-1} U(F(g)).
\]
Indeed the Library uses left translations, so the argument in (3) is
\((\theta g)^{-1}\). The factorization
\((\theta g)^{-1}\delta=\delta g^{-1}\) gives the inverse character.
The normalized coefficient operator at \(\delta\), including any half
modulus there, is represented by the given \(U\). Compatibility and
isometry of this coefficient operator are hypotheses.
