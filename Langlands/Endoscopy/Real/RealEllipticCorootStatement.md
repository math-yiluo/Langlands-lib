# Rank one normalization in the twisted sign centralizer

This module relates the integral coroots in `EllipticLattice` to the
operators of `EllipticOddRoots`. It is a coordinate calculation for the
dual side of the real twisted orthogonal comparison in
[AGIKMS, Appendix E.1](https://arxiv.org/abs/2410.13504v3). The formulas
come from the infinitesimal orthogonal action on bivectors and the
standard upper and lower generators of \(\mathrm{SL}_2\).

## Lie algebra calculation

Use \(B=\texttt{cross}\) and write \(D(u,v)x=B(v,x)u-B(u,x)v\). For a
skew operator \(X\), expansion and skewness give
\[
 [X,D(u,v)]=D(Xu,v)+D(u,Xv).
\]
In particular, if \(B(u,U)=1\), \(B(u,V)=B(v,U)=0\) and
\(B(v,V)=d\), the bracket of \(D(u,v)\) with \(D(U,V)\) is
\(-D(v,V)-dD(u,U)\).

For an integral cocharacter \(w\), `H w` acts by \((w_i,-w_i)\) on
plane \(i\) and by zero on the final plane. `H_bracket` computes its
commutator with each bivector by adding the pairings with its two axis
weights. For a lower index \(o\), take the positive root opposite to the
lower one. Its coroot is \(w=-\texttt{lowerVector}\ 2\ o\). Take \(E\)
to be the positive operator and \(F\) to be the lower operator multiplied
by \(-1\) for a long root and \(-c r_i\) for a short root, where \(c\)
is the final sign. Indeed on the final line \(v=V=(1,c r_i)\), the first
term in the bracket vanishes and \(d=2c r_i\). Thus the normalized
bracket gives the doubled axial coroot, independently of both signs.
The theorem `triple` proves `IsSl2Triple (H w) E F` by this calculation,
the pairing of the coroot with the lower root, and a nonvanishing check
on ordinary axes. It does not require completeness of the root operators.

## Integration statement

`RealEllipticCorootStatement` asserts for each such index the existence
of a group homomorphism from \(\mathrm{SL}_2(\mathbb C)\) into the
special orthogonal centralizer of the twisted sign. `RankOne` requires
that upper and lower transvections of parameter \(t\) act respectively by
\[
 I+tX+\tfrac12 t^2X^2,\qquad X=E,F,
\]
and \(\operatorname{diag}(a,a^{-1})\) by `ordinary` with multipliers
\(a^{w_i}\). This is a statement about complex points.

The file proves uniqueness by generation by transvections. For each
group element, the proof of `curves` varies the parameters in such a
product from zero to the specified values, using the polynomial formulas
to prove continuity of the action on any continuous vector family.
`mem_neutral` then places every image element in the identity component
for the pointwise topology. These consequences assume the rank one
formulas. The file does not prove existence of the homomorphisms or
identify a group scheme.
