# Open-cell hypotheses for p-adic quasi-split SO(2m+2)

Let $F$ be a p-adic field (`PadicField p`) with its canonical topology, $m\ge0$
and $d\in F^\times$. Let $G$ be `EvenOrthogonal.MatrixModel.points m d`, the
quasi-split $\mathrm{SO}_{2m+2}(F)$ of discriminant $d$ in the matrix model of
`Langlands.Endoscopy.Classical.EvenOrthogonalMatrixModel`, with the subspace
topology of `Langlands.Endoscopy.Classical.EvenOrthogonalJacquetCell`. For a
standard flag `s : EvenOrthogonal.StandardFlag m d` (cuts and an optional wing)
write $P=P_s$, $M=M_s$, $N=N_s$ for the data of `standardParabolic F s`, $N'$
for the integration domain `cellDomain F s` of `jacquetCell F s`, $\bar N$ for
its opposite radical, $w=$ `long s` for the representative of $w_0w_0^M$, and
$K$ for `integralModel F s`.

The theorem `GenericIntertwining.OpenCellComparisonStatement` compares two
continued Jacquet families at parameter zero. Besides the continuation and the
multiplicity-one hypotheses, it assumes that $P$ and the integration domain are
closed, that the open cell map is an open embedding, that the representative
lies in the two continuation subgroups, that the generic character has open
kernel on the domain and that the inflation of the inducing representation to
$P$ is smooth. This module states the corresponding facts for $G$, as five
propositions, each quantified over the prime $p$, the p-adic field $F$, the
rank parameter $m$, the discriminant $d$, the flag $s$ and, for the generic
character, the additive character $\psi$, together with their conjunction. The
module states them and does not prove them. Both the split case ($d$ a square) and the nonsplit quasi-split
case are covered by the same propositions.

## The statements

- `ClosedStatement`: $P$ and the integration domain $N'$ are closed subsets of
  $G$.
- `OpenCellStatement`: the map $P\times N'\to G$,
  $(p,u)\mapsto p\,w^{-1}u$, is an open embedding
  (`Topology.IsOpenEmbedding`). Since $w^{-1}N'w=\bar N$
  (`JacquetCell.mem_domain`), its image is $P\bar N w^{-1}$, a translate of the
  big cell $P\bar N$.
- `IntegralModelStatement`: $K$ is compact and open in $G$ and contains $w$.
  Here $K$ depends on $s$: it is the stabilizer in $G$ of a lattice adapted to
  the coordinates in which the flag of $s$ is standard.
- `WhittakerKernelStatement`: for a continuous nontrivial additive character
  $\psi$ of $F$ (`HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier`), the
  Whittaker character `MatrixModel.whittaker m d ψ.complex` of the maximal
  unipotent subgroup `MatrixModel.unipotent m d`,
  $u\mapsto\psi(u_{0,1}+\dots+u_{m-1,m})$ (defined in the matrix model),
  restricted to $N'$ through the inclusion `(jacquetCell F s).le`, has an open
  kernel.
- `ProjectionStatement`: the Levi projection $P\to M$ of the decomposition
  $P=M\ltimes N$ (`(standardParabolic F s).split.projection`) is continuous.
  Composed with a smooth representation of $M$, it gives a smooth
  representation of $P$, which is the smoothness hypothesis on the inflation
  in `OpenCellComparisonStatement`.

`IntegralModelStatement` supplies both of the hypotheses `c.long ∈ K` and
`c.long ∈ K'` of `OpenCellComparisonStatement` when the two Jacquet families
for the flag $s$ continue with respect to the same subgroup $K$.

`OpenCellHypothesesStatement` is the conjunction of the five statements, in the
order listed, at the same universe level.

## Mathematical background

The open Bruhat cell is the classical statement that the multiplication map
$P\times\bar N\to G$ is an open embedding onto $P\bar N$ (Borel–Tits). In the
coordinates `basis s`, in which the flag of $s$ is standard, $P$, $M$, $N$ and
$\bar N$ are the intersections of $G$ with block upper triangular, block
diagonal, block unipotent upper and block unipotent lower subgroups, and the
statement amounts to the block $LDU$ decomposition: an element near $1$
factors as $\bar u\,m\,u$, with factors depending continuously on it. The
other statements are elementary. $P$ and $N'$ are conjugates of subgroups cut
out by the vanishing of matrix entries; the Whittaker character is a continuous
additive character of a sum of matrix entries; the Levi projection keeps the
diagonal blocks in the adapted coordinates; and $K$ is the stabilizer of a
lattice, compact and open as the intersection of $G$ with a conjugate of
$\mathrm{GL}_{2m+2}(\mathcal O_F)$. In the adapted coordinates $w$ is a
monomial matrix with coefficients $\pm1$, which lies in
$\mathrm{GL}_{2m+2}(\mathcal O_F)$.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3: §1.2
(quasi-split even orthogonal groups and their standard parabolic subgroups),
§§1.7–1.8 (the Whittaker functional $\Omega(\pi_\lambda)$ on $I_P(\pi_\lambda)$,
the holomorphic continuation of the Jacquet integral
$\int_{N'}\omega(f(\tilde w_0^{-1}n'))\chi(n')^{-1}\,dn'$ with
$N'=\tilde w_0\bar N\tilde w_0^{-1}$), Appendix D.2 (Theorem D.2.1, whose
assumption on the action of the normalized intertwining operator on the generic
constituent rests for classical groups on these Whittaker functionals) and A.3
(the matrix realization). The integrand is evaluated on the cell
$P\tilde w_0^{-1}N'$ of the statements. The open Bruhat cell for a parabolic
subgroup and its opposite is in Borel and Tits, *Groupes réductifs*, Publ.
Math. IHÉS 27 (1965). The formulation of the hypotheses as five propositions
over the data `standardParabolic`, `jacquetCell` and `integralModel`, and the
flag-dependent lattice of `integralModel`, are internal to the Library.
