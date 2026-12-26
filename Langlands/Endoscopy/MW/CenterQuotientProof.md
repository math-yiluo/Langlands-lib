# Proof of the comparison of dual centers

`Langlands.Endoscopy.MW.centerQuotient` proves `CenterQuotientStatement`
for MW I.3.3 (2). Write \(A=Z_M^\Gamma\), \(Z=Z_G^\Gamma\), and
\(f(z)=z/\theta(z)\).

Evaluation on an omitted simple coroot after applying the twist is
evaluation on its inverse translate. Thus the action on the orbit
coordinates is pullback by \(\sigma^{-1}\). To lift an invariant tuple,
first lift it by `StandardLevi.eval_surjective`. The values on the
simple coroots are one on the Levi roots and invariant under both
\(\Gamma\) and the twist on the other roots. The two actions commute,
so `StandardLevi.lift_simple` for the finite product
\(\Gamma\times\langle\theta\rangle\) gives a simultaneous fixed lift
with these same values.

Evaluation on the standard generators identifies the points of the
torus with character lattice \(X=\mathbb Z^{(\Omega)}\) with the tuples
on the orbit set \(\Omega\). A tuple extends by integral linear
combination in the additive notation for \(\mathbb C^\times\).
Under this identification the surjection \(p\) from \(A\) to the
torus has kernel \(Z\), and \(pf=gp\), where \(g\) is pullback by
\(d=1-\sigma^{-1}\) on \(X\).

The simultaneous lift makes \(\ker f\to\ker g\) surjective with
kernel \(Z\cap\ker f\). The composite from \(A\) to the cokernel of
\(g\) is surjective with kernel \(Zf(A)\), since any preimage under
\(g\) lifts through \(p\). The two resulting quotient isomorphisms
carry the comparison to the natural map from \(\ker g\) to the
cokernel of \(g\), identifying their kernels. The linear permutation
of \(X\) has finite order since it is induced by a permutation of a
finite set. `torusIndex` therefore gives surjectivity, finiteness of
the kernel, and its order as the absolute determinant on the real
scalar extension of \(dX\).
