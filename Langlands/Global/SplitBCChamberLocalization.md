# Global chamber parabolics of split `Sp_{2n}` and `SO_{2n+1}` at a finite place

Module `Langlands.Global.SplitBCChamberLocalization`.

## Mathematical content

Let `K` be a number field and `G = splitBC K b n` the split group \(\mathrm{Sp}_{2n}\) (`b = .sp`) or
\(\mathrm{SO}_{2n+1}\) (`b = .oddSO`) over `K` (module `Langlands.Global.ClassicalMatrixModel`),
with standard Levi subgroup scheme `M = standardLevi K b n c` for a set of cuts `c`. In J. Arthur,
*The endoscopic classification of representations: orthogonal and symplectic groups*, AMS
Colloquium Publications 61 (2013), §2.3, the global intertwining operators \(M_{P'|P}(\lambda)\)
of the proof of Proposition 2.3.1 (pp. 83–86) run over the parabolic subgroups \(P, P'\) in the
set \(\mathcal P(M)\) of parabolic subgroups with Levi component `M` (p. 80). The tensor of
local `J` operators occurs at the foot of p. 84 and the normalized factorization in
(2.3.13)–(2.3.14), p. 85. On the global side we consider the block parabolic
subgroup schemes `chamberParabolic K b n e` of the *chamber weights* `e` (`IsChamberWeight K b n c
e`, module `Langlands.Global.SplitBCSameLeviIntertwining`). On the local side, over a p-adic
field `F`, they are the chamber parabolics `SplitBC.chamberParabolic F c lab h` of the *chamber
labels* `lab` (`SplitBC.IsChamberLabel c lab`, module
`Langlands.Endoscopy.Classical.SplitBCChamberParabolic`). This module matches the two
descriptions without proving exhaustion of `parabolicsWithLevi`. The comparison of
the weight predicates works over arbitrary fields for the bilinear equations. The
odd special orthogonal interpretation assumes characteristic different from two,
which includes all dyadic completions.

The global weights follow the convention of the dynamic subgroups of `GL_N` (the
entry `(i, j)` of the block parabolic vanishes when `e i < e j`), while the local labels follow
the opposite convention (the entry `(x, y)` vanishes when `lab y < lab x`, so that
`SplitBC.cutLabel b c` gives the standard upper parabolic). The two therefore correspond through
`lab = -e`.

## Results

- `gram_apply_rev_ne_zero`, `gram_apply_ne_zero_iff`: the entry `(x, y)` of the Gram matrix
  `SplitBC.gram b n K` is nonzero exactly when `y = rev x`.
- `sum_eq_zero_of_isSelfDual`: a self-dual label (`lab (rev x) = -lab x`) has sum zero.
- `isChamberWeight_iff_isChamberLabel_neg e`: `IsChamberWeight K b n c e` holds exactly when
  `SplitBC.IsChamberLabel c (fun x => -e x)` holds. Compatibility of `e` with the Gram matrix
  (`FormIsometry.IsFormWeight`: `e i + e j = 0` whenever the Gram entry `(i, j)` is nonzero, and
  `∑ e = 0` when the determinant is cut) amounts to self-duality of `-e`, since the Gram matrix
  is nonzero exactly on the antidiagonal and a self-dual label has sum zero. The level-set
  conditions agree because `cutWeight b n c = -cutLabel b c`. The two directions are
  `IsChamberWeight.isChamberLabel_neg` and `isChamberWeight_neg_of_isChamberLabel`. In
  particular whether `e` is a chamber weight does not depend on the field `K`.
- `localChamberParabolics F c`: the set of chamber parabolics `SplitBC.chamberParabolic F c lab h`
  over all chamber labels `lab` for `c`, a set of parabolics with Levi component the standard Levi
  subgroup `(SplitBC.standardParabolic F c).M` of the matrix model `SplitBC.points b n F`.
  `chamberParabolic_neg_mem_localChamberParabolics` places the chamber parabolic of `-e` for a
  global chamber weight `e` in it, and `toLevi_mem_localChamberParabolics` places the standard
  parabolic `(SplitBC.standardParabolic F c).toLevi` in it.
- At a finite place `v` of a number field `K`, let `F` be a p-adic field and
  `eF : F.Carrier ≃+* K_v` a ring isomorphism that is a homeomorphism, and let
  `finitePointsHomeomorph v F eF heF heF'` be the induced topological group isomorphism from
  `SplitBC.points b n F` onto the `K_v`-points of `splitBC K b n` (module
  `Langlands.Global.ClassicalMatrixModel`). For every weight vector `e` the following
  equivalences describe intersections with the ambient GL block subgroups.
  - `finitePointsHomeomorph_mem_chamberParabolic_iff`: the image of `g` is a `K_v`-point of the
    block parabolic subgroup scheme `chamberParabolic K b n e` exactly when
    `g ∈ SplitBC.labelParabolic F (fun x => -e x)`;
  - `finitePointsHomeomorph_mem_chamberUnipotent_iff`: the image of `g` is a `K_v`-point of the
    block unipotent intersection `chamberUnipotent K b n e` exactly when
    `g ∈ SplitBC.labelUnipotent F (fun x => -e x)`.

  For a chamber weight `e`, `finitePointsHomeomorph_mem_chamberParabolic_iff_mem_P` and
  `finitePointsHomeomorph_mem_chamberUnipotent_iff_mem_N` restate these with the subgroups `P`
  and `N` of the local chamber parabolic `SplitBC.chamberParabolic F c (fun x => -e x) _`. The
  Levi components need no separate statement: for every chamber weight the Levi component is
  the standard Levi, matched with `(SplitBC.standardParabolic F c).M` by
  `finitePointsHomeomorph_mem_levi_iff`.

## Proofs

The membership statements unfold the points of the block subgroup schemes of `GL_N` as the block
subgroups of `GL_N(K_v)` (`FormIsometry.mem_range_parabolicHom_iff`,
`FormIsometry.mem_range_unipotent_iff`), compute the matrix of the image of `g` as the entrywise
image under `eF` (`affinePointsEquiv_pointsHomeomorph`), and use that entrywise transport along a
ring isomorphism preserves the block subgroups of a weight
(`glRingEquiv_mem_blockParabolicSubgroup_iff`, `glRingEquiv_mem_blockUnipotentSubgroup_iff`). The
local subgroups of the label `-e` are by definition the preimages of the block subgroups of the
weight `-(-e) = e`. The sum of a self-dual label vanishes because reversing the coordinates
permutes them and negates the label.
