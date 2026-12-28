# Compact support after choosing the input by height

The compact modifications in Arthur, *A stable trace formula III. Proof of
the main theorems*, §3, pp. 32–33 and 36–38 must have compact support in
the regular classes modulo the prescribed central subgroup. A bound for
one fixed compact input needs to be applied to the varying slices of a test
with central character. This module gives the reduction for a source Levi.

Let $r_p$ be a family of linear forms on the compact orbital quotient of
$G$, indexed by Levi points regular in the ambient group. For compatible
central data on the Levi and ambient groups, `Inclusion.Translates` means
that translating the index by $z$ gives the form on the pullback of the
input by the ambient image of $z$. This holds in particular for
`Inclusion.Covariant` rows. Assume the map of the prescribed central
subgroups is surjective. Suppose for each compact orbital class the rows
are supported on the loci meeting a compact set modulo the Levi central
subgroup. Here `locus` specifies both the stable semisimple parameter and
the height. `Inclusion.projected_support` proves the same support property
when the input to $r_p$ is the height slice of $f$ at $H_G(j(p))$, where
$j$ is the Levi chart and $f$ is compact modulo the ambient central subgroup.
`restricted_support` allows restriction to a submodule of these tests.

The proof first shows in `central_parameter` that equality of parameters
persists after central translation. Jordan decomposition reduces this to
geometric conjugacy of the semisimple parts and invariance of the adjoint
action under a central factor. The height shifts additively, hence the
whole locus translates. Disjointness from the central saturation of a set
persists by translating back.

Choose a compact $K$ whose central translates cover the support of $f$.
The set $H_G(K)$ is finite. For each of its heights choose a compact bound
for the corresponding fixed input and take the union. A nonzero input
slice at $p$ meets the support of $f$ at a point $uv$ with $u$ central in
the prescribed subgroup and $v\in K$. Lift $u^{-1}$ into the Levi central
subgroup and shift $p$ by this lift. Its new ambient height is $H_G(v)$.
If the original locus missed the saturation of the union, the shifted row
vanishes by the bound at $H_G(v)$. Translation of the input multiplies the
original value by a nonzero character factor, so it vanishes as well.
