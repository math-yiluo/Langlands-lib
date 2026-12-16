# Finite-order extension of characters of torsion coinvariants

Let \(P,B\) be abelian groups with automorphisms \(\sigma,\sigma_B\).
`Langlands.GroupTheory.twistChange` is the homomorphism
\(h\mapsto h(\sigma h)^{-1}\). The group `TwistCoinvariants` is the
quotient \(P_\sigma\) by its image, with projection `twistClass`.
Its elements are the twisted conjugacy classes since changing \(p\) by
\(h\) gives \(hp(\sigma h)^{-1}\).

`Langlands.GroupTheory.CoinvariantExtensionStatement` assumes that
\(c:P\to B\) is equivariant and surjective, that \(B\) is finitely
generated and that `twistChange` maps \(\ker c\) onto \(\ker c\).
It asserts that the map \([p]\mapsto[c(p)]\) identifies \(P_\sigma\)
with \(B_{\sigma_B}\), that \(P_\sigma\) is finitely generated with
finite torsion subgroup \(T\), and that every homomorphism
\(\kappa:T\to D\) to an abelian group extends to a homomorphism
\(\chi:P_\sigma\to D\) of finite order and finite image.

This is an algebraic form of the extension step of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §§8.1.11–12, p. 139.
In that application \(c\) projects to the geometric component group,
Lang's theorem applies to the neutral component, and \(D\) is the
multiplicative group of the coefficient field. The identification of
\(H^1(k,P)\) with \(T\) is a separate cohomological comparison.

To see the origin of the hypotheses, a class mapping to the identity
can be represented in \(\ker c\) by lifting a change of twist from \(B\).
Lang surjectivity there kills the class. The resulting finitely generated
abelian group has free quotient by \(T\), so one can choose a retraction
onto \(T\) and compose it with \(\kappa\). This explains the arbitrary
target and the finite image. The Lean file states the result without
proving it.
