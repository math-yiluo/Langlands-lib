# The unit orbital integral for inversion

`Inversion.orbital` specializes `twistedUnitIntegral` to the split
one-dimensional torus with inversion, with the trivial character and the unit
and measures of `InversionUnit`. This is the integral of Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §§2.2–4, pp. 121–124,
before division by the component index. The computation here is derived
directly for this torus.

Let \(D\) represent the square classes, choosing units on classes containing a
unit. Write \(K=\mathcal O_F^\times\) and \(S\) for its image in
\(F^\times/F^{\times 2}\). The character and weight are one.
`pullback` uses `Representatives.support_iff` to identify the function
on the quotient by the trivial connected centralizer, pulled back to
\(F^\times\), with
\[
  x\longmapsto {\bf 1}_S(r){\bf 1}_K(x)
\]
for the representative \(D(r)\). In particular `integrable` follows by the
measurable equivalence of the quotient with \(F^\times\) and finiteness of
the measure of \(K\).

For a nonarchimedean local field of characteristic zero and residue
characteristic greater than two, `orbital_eq` evaluates the integral at
\({\bf 1}_S(r)\). The discriminant factor is one by `factor`, and the
remaining integral uses the Haar normalization \(\mathrm{vol}(K)=1\).
