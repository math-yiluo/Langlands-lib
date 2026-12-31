# Symmetry of the normalized parabolic constant term

Consider ordinary parabolic coordinates $C$ and an involutive continuous
group automorphism $\sigma$ of the ambient group. Assume $\sigma$ preserves
the unipotent and compact integration subgroups, and acts on the embedded
Levi by the map $s$ in inducing coordinates. These are the geometric
hypotheses `ParabolicModel.Coordinates.Symmetry`.

`OutsideSymmetryStatement` asserts that $f'(\sigma x)=f(x)$ implies
$$
 C(f')(s y)=C(f)(y)
$$
for the normalized constant term. In particular every normalized indicator
at a compact open level in the identity subgroup preserved by $\sigma$
has an $s$-invariant constant term. The level can be required to lie in
any prescribed open subgroup.

The intended application is the residual descent in `OutsidePlace.Enlarged`.
When $s(m,y)=(m,c(y))$ this gives precisely the symmetry of the residual
slices. The motivating case is the restriction to the identity component
for even orthogonal groups in AGIKMS, Remark 1.6.2, pp. 22–23, combined
with induction for the enlarged parameters of Arthur, §1.5, (1.5.1)–(1.5.2).
The equality is a consequence of the parabolic integral in the Library.
An application must still exhibit the involution on the chosen coordinates.
