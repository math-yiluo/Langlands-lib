# Simultaneous descent of a Lie vector and a group element

Let \(G\) be an affine group scheme locally of finite type over a field
\(k\), and let \(B\) be a commutative \(k\)-algebra. For a Lie vector
\(X\) and group element \(t\) over \(B\), `SameStabilizer X t` means that
the stabilizer of \(X\) for the adjoint action of \(G(B)\) is the
centralizer of \(t\) in \(G(B)\). This condition is only tested over \(B\).

`JointDescentStatement` first asserts that two conjugators give the same
image of \(X\) precisely when they give the same image of \(t\). Suppose
also that \(A\) is embedded in \(B\) with image the common fixed ring of
a family of \(k\)-algebra endomorphisms of \(B\). Each endomorphism must
carry the pair \((X,t)\) to a simultaneous conjugate. Then for any
\(g\in G(B)\), the vector \(\operatorname{Ad}(g)X\) comes from \(A\)
if and only if \(gtg^{-1}\) does.

This elementary descent lemma is derived for the passage between rational
and adelic conjugacy in Waldspurger, *Le lemme fondamental implique le
transfert* (1997), §10.9, p. 224. It allows a common conjugator to be
used when comparing a Lie orbit with a group orbit in the obstruction
calculation. It assumes a pair with the specified properties and does
not assert its existence. The fixed ring condition suffices because both
group points and Lie vectors descend by their coordinates.
