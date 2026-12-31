# The stable source pairing and the rational character

`SourcePairingStatement` identifies the intrinsic representative $a'$ of the endoscopic cocycle, proves independence of the geometric representative in the source pairing, and reduces its evaluation on rational conjugates to adjointness and the classical normalization at a torus through one z-extension.

The quantifier in `SourcePairingStatement` ranges over geometric data with the [torus correspondence](../TransferFactor/ToralRelativeStatements.md). The cochain `aPrime` represents the central parameter of such a datum. The separate normalization test requires a torus and a comparison of pairings on complexes.

## The invariant and its sign

Fix a [geometric datum](GeometricDatum.md) over a nonarchimedean local field of characteristic zero. The cochain `aPrime` in characters of the algebraic fundamental group represents `datum.cocycle` in the given matrix chart. It is continuous and corresponds to `omega` in both conventions. Thus the same representative enters [the dual source class](SourceParameter.md) and the character comparison.

At $p\in G(F)$ fix source torus data, $s$ and a regular $b$ satisfying the compatibility equation with $a'$. The class $\kappa=(b^{-1},r(s))$ is a cycle. Given a pairing $Q$ of the twisted complexes, for fixed $q$ the value $Q(z,\kappa)$ is independent of the representative $z$ of [the source invariant](SourceInvariant.md) of $(p,q)$ in these coordinates.

Let $P$ pair the abelianization complexes. Suppose that the maps `project` and `pullback` are adjoint for $P,Q$, and that $P$ satisfies `Tested` below. If $q=h^{-1}p\alpha(h)$ with $h\in G(F)$, then
$$
Q(z,\kappa)^{-1}=\omega'(h),\qquad Q(z,\kappa)=\omega_D(h).
$$
`Convention.thirdMultiplier` applies the inverse to the change of the third term for $\Delta'$ and leaves that change unchanged for $\Delta_D$. These are the character values required when the other terms are fixed.

## The torus test

`Tested` requires one `TorusTest`. Take a z-extension $Z\to G$ and a homomorphism $Z\to T$ to a torus. A continuous torus parameter must pull back to the restriction of $a'$ on $Z$. For the comparison take a common pair of complexes with pairing and adjoint maps to the abelianization and torus complexes. The two pulled back parameters must agree modulo a total boundary. Each rational point of $Z$ must have a geometric cycle mapping to an abelianization representative of its image in $G$ and to its image in $T$. Finally the pairing for $[1\to T]$ on rational points against the torus parameter must give its classical torus character, as in the corrected reading of (A.3.13). The test formulates sufficient hypotheses for the comparison. It does not construct the complexes of the z-extension or prove that a test exists.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §5.1 pp. 55–57, Theorem 5.1.D and the comparison by (5.1.3) and (5.1.4).
- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §4.3 p. 11 on (A.3.13) and §§5.3–5.4 pp. 14–15 on the two character conventions and the inverse pairing for the prime factor.
