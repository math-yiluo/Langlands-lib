# Open-cell hypotheses for p-adic Sp and odd SO

Let $F$ be a p-adic field (`PadicField p`) with its canonical topology, and let
$G$ be `SplitBC.points b n F.Carrier`, that is $\mathrm{Sp}_{2n}(F)$ or
$\mathrm{SO}_{2n+1}(F)$ in the antidiagonal realization of AGIKMS A.3, with the
subspace topology of `Langlands.Endoscopy.Classical.SplitBCJacquetCell`. For a
set of cuts $c$ (`EvenOrthogonal.Cuts n`) write $P=P_c$, $M=M_c$, $N=N_c$ for
the data of `standardParabolic F c`, $\bar N$ for the opposite radical and
$w=$ `long` for the representative of $w_0w_0^M$ in `jacquetCell F c`, and $K$
for `integralModel F b n`.

The theorem `GenericIntertwining.OpenCellComparisonStatement` compares two
continued Jacquet families at parameter zero. Besides the continuation and the
multiplicity-one hypotheses, it assumes that $P$ and the integration domain are
closed, that the open cell map is an open embedding, that the representative
lies in the two continuation subgroups, that the generic character has open
kernel on the domain and that the inflation of the inducing representation to
$P$ is smooth. This module states the corresponding facts for the split groups
above, as five propositions, each quantified over the prime $p$, the p-adic field $F$, the
family $b$, the rank $n$ and, where it occurs, the set of cuts $c$, together
with their conjunction. The module states them and does not prove them.

## The statements

- `ClosedStatement`: $P$ and the integration domain $N$ of the Jacquet cell
  are closed subsets of $G$.
- `OpenCellStatement`: the map $P\times N\to G$,
  $(p,u)\mapsto p\,w^{-1}u$, is an open embedding
  (`Topology.IsOpenEmbedding`). Since $w^{-1}Nw=\bar N$, its image is
  $P\bar N w^{-1}$, a translate of the big cell $P\bar N$.
- `IntegralModelStatement`: $K$ is compact and open in $G$ and contains the
  representative $w$ of every standard parabolic subgroup. The subgroup $K$
  does not depend on $c$, so the same $K$ serves for all of them.
- `WhittakerKernelStatement`: for a continuous nontrivial additive character
  $\psi$ of $F$ (`HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier`), the
  generic character `SplitBC.whittaker b n ψ.complex` of the maximal unipotent
  subgroup, restricted to $N$ through the inclusion `(jacquetCell F c).le`,
  has an open kernel.
- `ProjectionStatement`: the Levi projection $P\to M$ of the decomposition
  $P=M\ltimes N$ (`(standardParabolic F c).split.projection`) is continuous.
  Composed with a smooth representation of $M$, it gives a smooth
  representation of $P$, which is the smoothness hypothesis on the inflation
  in `OpenCellComparisonStatement`.

`IntegralModelStatement` supplies both of the hypotheses `c.long ∈ K` and
`c.long ∈ K'` of `OpenCellComparisonStatement` when the two Jacquet families
continue with respect to the same subgroup $K$.

`OpenCellHypothesesStatement` is the conjunction of the five statements, in the
order listed, at the same universe level.

## Mathematical background

The open Bruhat cell is the classical statement that the multiplication map
$P\times\bar N\to G$ is an open embedding onto $P\bar N$ (Borel–Tits). For
the groups here it amounts to the block $LDU$ decomposition. An element of $G$
near $1$ has invertible leading block minors and factors as $\bar u\,m\,u$ with
$\bar u\in\bar N$, $m\in M$, $u\in N$, and the factors depend continuously on
the element. The other statements are elementary. $P$ and $N$ are cut out by
the vanishing of matrix entries; the generic character is a continuous
additive character of a sum of matrix entries; the Levi projection keeps the
diagonal blocks; and $K$ is the stabilizer of a lattice, compact and open as
the intersection of $G$ with a conjugate of $\mathrm{GL}_d(\mathcal O_F)$.
The entries of $w$ are $0$, $\pm1$, and for $\mathrm{SO}_{2n+1}$ also $\pm2$
and $\pm\tfrac12$ in the positions that the lattice scaling of
`integralModel` makes integral.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3:
§§1.7–1.8 (the Whittaker functional $\Omega(\pi_\lambda)$ on $I_P(\pi_\lambda)$,
the holomorphic continuation of the Jacquet integral
$\int_{N'}\omega(f(\tilde w_0^{-1}n'))\chi(n')^{-1}\,dn'$ with
$N'=\tilde w_0\bar N\tilde w_0^{-1}$), Appendix D.2 (Theorem D.2.1, whose
assumption on the action of the normalized intertwining operator on the generic
constituent rests for classical groups on these Whittaker functionals) and A.3
(the matrix realization). For the groups here $N'=N$, and the integrand is
evaluated on the cell $P\tilde w_0^{-1}N$ of the statements. The open Bruhat
cell for a parabolic subgroup and its opposite is in Borel and Tits,
*Groupes réductifs*, Publ. Math. IHÉS 27 (1965).
The formulation of the hypotheses as five propositions over the data
`standardParabolic`, `jacquetCell` and `integralModel` is internal to the
Library.
