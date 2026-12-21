# The chamber geometry of the parabolic subgroups of the p-adic classical groups

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal
and symplectic groups*, AMS Colloquium Publications 61 (2013), §2.3,
pp. 80–83: the set \(\mathcal P(M)\) of parabolic subgroups with Levi
component \(M\) (p. 80) over which the multiplicative property (2.3.9) of
Proposition 2.3.1 (p. 83) is asserted. The statement is the standard
description of \(\mathcal P(M)\) by the chambers of the root hyperplanes in
\(\mathfrak a_M\), recalled on the Markdown page of
`Langlands.Endoscopy.GenericIntertwining.LeviChambers`, for the matrix models
of the quasi-split classical groups in the Library.

## Statement

`ClassicalChamberStatement.{u, v} : Prop` is the conjunction of three
assertions of `ChamberGeometry std` (module
`Langlands.Endoscopy.GenericIntertwining.LeviChambers`), one for each family of
matrix models with its standard parabolic decompositions:

1. For every prime `p`, p-adic field `F : PadicField p`, `b : SplitBC.Family`
   and `n : ℕ`: the group `SplitBC.points b n F.Carrier`, which is
   \(\mathrm{Sp}_{2n}(F)\) for `b = .sp` and \(\mathrm{SO}_{2n+1}(F)\) for
   `b = .oddSO`, with `std c = SplitBC.standardParabolic F c` for
   `c : EvenOrthogonal.Cuts n` (module
   `Langlands.Endoscopy.Classical.SplitBCJacquetCell`).
2. For every `F`, `m : ℕ` and discriminant `d : F.Carrierˣ`: the quasi-split
   group \(\mathrm{SO}_{2m+2}(F)\) of discriminant `d`,
   `EvenOrthogonal.MatrixModel.points m d`, with
   `std s = EvenOrthogonal.MatrixModel.standardParabolic F s` for standard flags
   `s : EvenOrthogonal.StandardFlag m d` (module
   `Langlands.Endoscopy.Classical.EvenOrthogonalJacquetCell`).
3. For every `F`, quadratic extension `E` of `F` (both p-adic fields, with
   `Algebra F.Carrier E.Carrier`, `Algebra.IsQuadraticExtension` and the scalar
   tower over `Padic p`), `b` and `n`: the quasi-split unitary group
   `QuasiSplitUnitary.points F E b n` of size `SplitBC.size b n`, with
   `std c = QuasiSplitUnitary.standardParabolic F E b c` for
   `c : EvenOrthogonal.Cuts n` (module
   `Langlands.Endoscopy.Classical.UnitaryJacquetCell`).

The topologies are those of the scoped instances `SplitBC.PadicPoints`,
`EvenOrthogonal.MatrixModel.PadicPoints` and `QuasiSplitUnitary.PadicPoints`
with the canonical topology of p-adic fields.

Unfolded, each conjunct says: for every standard index `i` and every `g` in the
group, with `M = g M_i g⁻¹`, `S = parabolicsWithLevi std M` and
`d = chamberDistance std M`, the function `d` vanishes exactly on the diagonal
of `S`, is symmetric on `S`, every two members of `S` at distance `k + 1` are
joined through a member of `S` at distance `1` from the first and `k` from the
second, and crossing from a member of `S` to one at distance `1` changes the
distance from any member of `S` by exactly one.

## Remarks

- This file states the assertion and does not prove it. A proof identifies,
  for each model and each Levi subgroup `M`, the Levi subgroups containing `M`
  with the intersections of root hyperplanes in \(\mathfrak a_M\), and the
  members of \(\mathcal P(M)\) with the chambers.
- The full even orthogonal group \(\mathrm O_{2m+2}\) is not among the three
  families. The Library models it as `ClassicalTits.Even.fullPoints m d`
  (module `Langlands.Endoscopy.Classical.TitsEvenFull`), whose standard
  parabolic decompositions `ClassicalTits.Even.fullParabolic h F s` take a proof
  `h` of `ClassicalTits.Even.FullParabolicStatement`. Its Levi subgroups are
  centralizers of split tori in the disconnected group, and some of them, such
  as \(\mathrm{GL}_{n_1}\times\dots\times\mathrm{GL}_{n_{k-1}}\times\mathrm O_2\)
  containing \(\mathrm{GL}_{n_1}\times\dots\times\mathrm{GL}_{n_{k-1}}\times\mathrm{GL}_1\),
  do not correspond to root hyperplanes; the chamber geometry of that model
  needs a separate argument.
