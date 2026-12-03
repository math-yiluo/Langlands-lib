# The unipotent fibres of the minuscule similitude double coset

Fix a minuscule exponent `a`. At each label the upper radical consists of
the entries with row exponent one, column exponent zero, and row index
smaller than column index. `skewRadical a` is the space of tensors over the
coefficient extension with coordinates supported on the upper radical that
are skew for the involution. The product of any two of its elements
vanishes, so `radicalPoint x = 1 + x` is a unipotent similitude point with
inverse `1 - x`. It lies in the integral level exactly when `x` is integral
(`radicalPoint_mem_level_iff`).

`MinusculeFibre a` is the set of cosets in the support of `D.phi` with
Iwasawa exponent `a`. Let `t` be a cocharacter point for `a` in the support.
`radicalCoset x` is the coset of `(1 + x) t` for integral `x`. It has
exponent `a` because conjugation by `t⁻¹` divides the radical entries by `p`.

`exists_radicalCoset` shows that every coset in the fibre arises this way.
Let `P` and `Q` be the projectors onto the valuation-one and
valuation-zero positions, respectively. For a representative `g = tu` with
`u` upper unipotent, the matrix `d = P + QgQ` is upper unipotent, and its
inverse is integral by the finite geometric series. The graph matrix
`X = PgQd⁻¹` satisfies `gQ = (Q + X)d`. The columns of `gQ` are isotropic,
because the involution exchanges `P` and `Q` and `g` is a similitude.
Cancelling `d` in this equality makes `X` skew over the field. For the
remaining factor `v = t⁻¹(1 - X)g`, one has `PvQ = 0`, `Qv = Qg` and
`v⁻¹P = p g⁻¹P`. The last equality makes `v⁻¹P + Q` integral and upper
unipotent, and its integral inverse recovers `Pv`. Hence `v` and `v⁻¹` are
both integral, and `g = (1 + X) t v` with `v` in the level. The argument
uses isotropy over the field and applies in every residue characteristic.

`radicalCoset_eq_iff` shows that two such cosets agree exactly when the
difference of their radical tensors is integral after division by `p`. The
fibre is therefore in bijection with the lattice of integral skew radical
tensors modulo `p` times that lattice.

The description refines the minuscule double coset of `f_μ` in Kottwitz
(1984), Theorem 2.1.3 and §2.3, using the matrix coordinates of the chart
over the unramified extension.
