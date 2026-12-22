# Openness of the kernel of the leading-term action

`Langlands.Endoscopy.Weighted.Facet.kernelOpen` proves `KernelOpenStatement`
of `FacetModelImage`. Fix a chart `C`, a rational position $v$ and tame
coordinates `f : C.Coordinates`. Consider the rational points $g$ that lie in
the full fixer (`C.Fixes v g`) and satisfy
$\operatorname{lead}_d(Y)=\operatorname{lead}_d(X)$ whenever $X,Y$ lie in the
lattice `f.lattice v d` with $Y=g\cdot X$. These points form an open set in
the topology of rational points. The hypotheses of `KernelOpenStatement` on
Waldspurger goodness, the rank, normalization, realization and position are
not used: the set is open for every chart, position and choice of
coordinates.

This set is the kernel of the action of the full fixer on the graded
pieces, that is, on leading terms at all depths: by `gradePerm_ker_eq` of
`FacetModelImage` it is the image in the rational points of the kernel of
`Chart.Coordinates.gradePerm`. It is not a reduction kernel of the full
fixed group, such as the kernel of a map onto a reductive quotient over the
residue field or a pro-unipotent radical. The module identifies it only
through leading terms, and it proves no comparison, in either direction,
between this set and such a reduction kernel.

## Proof

**Leading terms.** For $X,Y$ in the lattice of depth $d$,
`Chart.Coordinates.leading_zero_iff` gives
$\operatorname{lead}_d(Y)=\operatorname{lead}_d(X)$ iff $Y-X$ lies in the
strict lattice `f.strict v d`. So the set in question is the set of
$g$ in `C.fixer v` with $g\cdot X-X\in$ `f.strict v d` for every $d$ and
every $X\in$ `f.lattice v d` (`FixerTopology.mem_kernel_iff`).

**A subgroup.** `FixerTopology.kernel C v f` is this set, bundled as a
subgroup. The rational adjoint action is additive (`FixerTopology.smul_sub`).
For products,
$$
(gh)X-X=\bigl(g(hX)-hX\bigr)+(hX-X),
$$
and $hX$ lies in the lattice of depth $d$ again
(`Chart.Coordinates.smul_mem_lattice`). For inverses,
$g^{-1}X-X=-g^{-1}(gX-X)$, and the full fixer preserves strict lattices
(`Chart.Coordinates.smul_mem_strict`).

**A neighbourhood of the identity.**
`FixerTopology.exists_nhds_sub_mem_lattice` gives an open neighbourhood $U$
of $1$ such that $g\cdot X-X\in$ `f.lattice v (d + 1)` for all $g\in U$,
all $d$ and all $X\in$ `f.lattice v d`. It applies
`FixerTopology.exists_nhds_diff` (module `FacetFixerTopologyProof`) with
$q=$ `scale F 1` $=e^{-s}$, where $s$ is the logarithmic scale of $F$. By
`Chart.Coordinates.splitBound_iff` and `FixerTopology.splitBound_iff`, the
extension of $X$ to the separable closure has weighted coordinate bound of
radius `scale F d`. The extension of $g\cdot X-X$ is
$\mathrm{Ad}(g)Y-Y$ (`Chart.extend_smul` and `FixerTopology.extend_sub`), so
it has radius `scale F 1 * scale F d` $=$ `scale F (d + 1)` (`scale_add`).
This is the split bound of depth $d+1$. The point is that one neighbourhood
works for all depths $d$ at once.

**Openness.** `Chart.Coordinates.lattice_add_le_strict` puts the lattice of
depth $d+1$ inside the strict lattice of depth $d$. Hence the intersection
of the full fixer and $U$ lies in `FixerTopology.kernel C v f`. This
intersection is open, because the full fixer is open
(`FixerTopology.isOpen_fixer`), and it contains $1$. A subgroup that is a
neighbourhood of $1$ in a topological group is open
(`Subgroup.isOpen_of_mem_nhds`). This is `FixerTopology.isOpen_kernel`, and
`kernelOpen` unfolds the statement to it.
