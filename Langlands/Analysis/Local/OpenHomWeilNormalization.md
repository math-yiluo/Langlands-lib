# Weil normalization of the kernel of an open homomorphism

`isMulRightInvariant_closedNormalSubgroup` proves that Haar measure on a
closed normal subgroup of a second-countable locally compact Hausdorff group
with two-sided Haar measure is right invariant. The modular character is
trivial on the ambient group by the formula for right translation of Haar
measure. Its restriction to the subgroup is the subgroup's modular character,
by `modularCharacter_normalSubgroup`.

For a continuous open surjection \(q:G\to D\) of topological groups,
`leftQuotientKerHomeomorphOfOpenSurjection` identifies the left quotient by
\(\ker q\) with \(D\). It uses `leftQuotientHomeomorphOfOpenHom` with the
trivial subgroup of \(D\), then identifies the trivial-subgroup quotient with
\(D\).

Let \(q:G\to D\) be a continuous open surjection of second-countable locally
compact Hausdorff groups with \(D\) abelian. Given a two-sided Haar measure on
\(G\) and a Haar measure \(\mu_D\) on \(D\),
`exists_isCompatible_ker_map_eq` supplies a two-sided Haar measure on \(\ker q\)
and a compatible measure on \((\ker q)\backslash G\) whose pushforward is
\(\mu_D\).

The proof starts with arbitrary Haar measure on the kernel and uses
`compatibleMeasureExists` for the quotient. The homeomorphism
`leftQuotientKerHomeomorphOfOpenSurjection` takes right translation by \(g\)
to right translation by \(q(g)\), so the pushed-forward measure is regular, nonzero and right
invariant. Commutativity makes it left invariant. If it is \(c\mu_D\), Haar
uniqueness gives \(c>0\). Multiplying the kernel measure by \(c\) divides the
compatible quotient measure by \(c\) through
`IsCompatible.smul_eq_smul`, giving the required pushforward.
