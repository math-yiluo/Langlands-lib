# Realized transfers on the height domains

Module `Langlands.Stabilization.Ordinary.HeightTransfer`, namespace
`Langlands.Stabilization.Ordinary.HeightRows`.

## Purpose

The module `Langlands.Stabilization.Ordinary.HeightRows` states formulas for the rows of
projected transfer on the height domains and derives `ProjectedTransfer.Compatible` for
the rows whose target tuple lies in the height domain (`relevant`). This module applies
that to the realized transfers `Langlands.Stabilization.Geometric.RealizedTransfer` of the
geometric recursion: it builds one whose restriction maps are the realizations on the
height domains, evaluates the transferred evaluation `Compatible.onRange` on matching
pairs, and describes the matching relation `RealizedTransfer.Match` by orbital equations.
The matching relation is the one used by the geometric auxiliary data
`AuxiliaryTransfer.Match` through `RealizedTransfer.auxiliary`.

Throughout, `A : RealizedTransfer Db c` has source tests `A.setup.source.At V`, target
tests `A.setup.target.At V`, restriction maps `A.src` and `A.tgt` into the geometric test
spaces, transfer data `A.data` with `A.data.exceptional ⊆ V` (`A.good`), and distribution
basis `A.basis` of the auxiliary group with stably null subspace `A.basis.stablyNull`.
`A.Match f g` means that some source test `a` with `A.src a = f` has a finite transfer `b`
(`IsTransferAt A.data V a b`) with `g - A.tgt b` stably null.

## Normalization at the rows

* `RowNormalization D V N`: for every row `j ∈ relevant D V` there are a regular stable
  class `δ` of the auxiliary group and a unit `a` such that, for every test `f`
  supported on the designated tuple (`OnTarget`), the sum
  over the orbits of `δ` of the normalized lifts of `N` is `a` times
  `targetStable T V D.stable (rowTarget D V j) f.val`. It is the counterpart, at the target
  tuples of the rows, of `StableNormalization` (which fixes one lift in each stable class).
  This is an additional proportionality assumption on functionals, used only to test a
  given representative directly. A strongly `G`-regular point need not be regular
  modulo the central torus. For example, a diagonal matrix with eigenvalues `1,−1`
  is regular in `GL₂` but is conjugate to its translate by `−1`. In particular,
  the existence of such a proportionality for all rows does not follow just by
  selecting the stable class of each target tuple.
* `targetStable_eq_zero`: under `RowNormalization`, a test in `B.stablyNull`
  supported on the designated tuple has vanishing
  stable orbital integral at the target tuple of every row in the height domain. This is
  the characterization `RegularNormalization.null` of the stably null subspace, read at
  one stable class.

## The realized transfer of the height domains

* `heightTransfer`: the `RealizedTransfer` built from a realized representative, its
  auxiliary data with quasi-split designated component, transfer data with all exceptional places in `V`, a distribution basis of the auxiliary
  group, and restriction maps `src`, `tgt` whose values are the realizations
  `sourceRealize` and `targetRealize` on the height domains. Its rows are `relevant data V`
  and its compatibility is `HeightRows.compatible`; ellipticity of the datum comes from the
  representative (`rep.property.2`). The hypotheses are those of `compatible`: the three
  statements `SourceRowStatement`, `TargetRowStatement`, `StableDetectionStatement`,
  `ImageCompatible`, `TorusDensity` at all places of `V`, σ-finiteness of the
  quotient measures on both sides, `TorusCoherent` on the target side, and
  `StableNormalization`. The real character comparison and density conditions
  are described in `HeightRows`.

## Matching pairs, lifts and stable classes

These results apply to every realized transfer `A`, whatever its rows. Where
`H : A.data.Hypotheses` occurs it supplies local existence and determination for `A.data.matrix`
at every finite place and the joint infinite block, and the fundamental lemma
for unit tests outside `A.data.exceptional`. The inclusion `A.good`
puts all those exceptional places in `V`.

* `match_of_transfer`: a finite transfer `b` of `a` gives `A.Match (A.src a) (A.tgt b)`.
* `exists_match` assumes `H` and surjectivity of `A.src`. For any geometric source
  test choose a lift `a` by surjectivity. Since `A.data.exceptional ⊆ V`,
  `A.data.existsAt H A.good a` supplies a finite transfer at `V`. Its realization
  is a matching test of the auxiliary group.
* `exists_admissible_match` shows that under `H` and `RealizedTransfer.AdmissibleLift`, every admissible test
  has an admissible matching test. The admissible lift provides `a` with `A.src a = f` and
  an admissible `g` whose stable class is the pulled-back value of `a`; by
  `Compatible.pull_match` this is the stable class of `A.tgt b` for a finite transfer `b`.
* `hasTransfer`: the two conditions of `AuxiliaryTransfer.HasTransfer` for the geometric
  auxiliary data `A.auxiliary` (whose matching relation is `A.Match`), from
  `exists_match` and `exists_admissible_match`, when `A.src` is surjective and the
  admissible lift holds. This argument uses the inclusion `AdmissibleLift` as a
  hypothesis. It does not construct a cutoff for the support.
* `onRange_eq_of_match`: if `A.Match (A.src a) g`, the transferred evaluation
  `A.compatible.onRange` at the restriction of `a` is the stable class of `g`. The value
  depends only on the restriction `A.src a` and the stable class of `g`.
* `sub_mem_of_match`: two tests matching the same geometric test differ by a stably null
  test (by `Compatible.eq_of_match`).
* `match_of_sub_mem`: a test differing from a matching test by a stably null test matches
  as well. So the stable class of a match is determined by the source, while the test in
  that class is an arbitrary representative.

## Matching as orbital equations

* `OrbitalEquations` is the representative formula on the height domains, with
  the concrete factors, normalized integrals and rational transversals of
  `HeightRows`. `equations_of_transfer` proves it for the realizations of any
  `IsTransferAt` pair by the two row formulas.
* `match_iff_exists_representative` treats **arbitrary** geometric tests `f, g`
  under the realization and compatibility hypotheses and `H`. It requires no
  `RowNormalization`. The criterion is that `f` lies in the range of `A.src`
  and some `b` realizes a test in the stable class of `g` satisfying
  `OrbitalEquations` with `f`. A match provides such a `b` by finite transfer.
  Conversely choose a lift of `f` and a finite transfer `b₀` of this lift.
  The equations and the row formulas give zero target rows for `b − b₀` on
  `relevant`. By `mem_stablyNull` its realization is stably null. Adding the
  original stably null difference proves that `g` matches `f`.
* `match_iff`: for a realized transfer `A` whose restriction maps are the realizations on
  the height domains, under the hypotheses of `heightTransfer`, `RowNormalization` and the
  local hypotheses `H : A.data.Hypotheses`, and for source and target tests `a`, `b`,
  `A.Match (A.src a) (A.tgt b)` holds exactly when, for every row `j ∈ relevant A.data V`,

  `targetStable … (rowTarget A.data V j) (targetRealize … b) = ∑ x ∈ sources A.data V j, factor A.data V j x * sourceOrbital … x (sourceRealize … a)`.

  In the representative coordinates of Arthur p. 64, the stable orbital integral
  of the target equals the sum over the
  rational classes in the image of the transfer factors times the normalized orbital
  integrals of the source. Proof: if `A.Match` holds through `a₀`, `b₀`, then
  `A.tgt b - A.tgt b₀` is stably null and supported on the designated tuple
  by `targetRealize_onTarget` applied to `b - b₀`. Thus its stable orbital integrals
  at the relevant rows vanish (`targetStable_eq_zero`). By `TargetRowStatement`
  the target rows of `b` and `b₀`
  agree, those of `b₀` equal the source rows of `a₀` (finite transfer), and by
  `SourceRowStatement` these are the orbital sums of the realization of `a₀`, which is the
  realization of `a` since `A.src a₀ = A.src a`. Conversely, use `b` itself in
  `match_iff_exists_representative`.

## Sources

* J. Arthur, *A stable trace formula I. General expansions*, J. Inst. Math. Jussieu 1
  (2002), §4, pp. 58–66 (the map `f ↦ f'`, the representative formula on p. 64
  and independence modulo stably null functions). The change to the basis
  factors in (4.9) is separate from these comparisons.
