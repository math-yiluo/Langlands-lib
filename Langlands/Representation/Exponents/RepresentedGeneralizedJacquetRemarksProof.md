# Renard VI.9.1, bound and Remarks 1–2, along an arbitrary parabolic

Module `Langlands.Representation.Exponents.RepresentedGeneralizedJacquetRemarksProof`,
namespace `Langlands.Aubert.General.RepresentedParabolic`.

The module contains one theorem,

`representedGeneralizedJacquetRemarks :
  RepresentedGeneralizedJacquetRemarksStatement.{u, v}`,

for arbitrary independent universe levels `u` (field) and `v` (representation carrier). Its
type is exactly the Library proposition `RepresentedGeneralizedJacquetRemarksStatement` of
module `Langlands.Representation.Exponents.RepresentedCanonicalSectionStatements`; the
statement and its comparison with the source are explained in
`RepresentedCanonicalSectionStatements.md`.

The source is David Renard, *Représentations des groupes réductifs p-adiques*, French edition
dated 9 July 2026, VI.9.1: the bound `b ≤ c(G, K)` in the Proposition and Remarks 1–2 with
their proof (printed pp.197–198, PDF pp.203–204). The registered source is
`renard-2026-representations-groupes-reductifs-padiques`, with SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.

## What is proved

For the data of the statement (actual rational parabolics `P = MN` and `P̄ = M N̄` with the
same Levi and `P(k) ∩ P̄(k) = M(k)`, a compact open `K`, and an `M(F)`-central `g` with
`Jacquet.IsIwahoriContraction K N(F) M(F) N̄(F) g`), and writing `V^K_0` for the kernel
supremum and `V^K_*` for the stable image of the compressed action of `g` on `V^K`:

* (bound) for every `c` bounding the rank of the `K`-fixed vectors of every irreducible
  smooth representation, every power of exponent `s ≥ c` of the compressed action has range
  `V^K_*` and kernel `V^K_0`, for every smooth representation on a carrier in `Type v`;
* (Remark 1) every other `M(F)`-central `g'` with the same contraction conditions has the
  same kernel supremum and stable image;
* (Remark 2) there are compact open subgroups `C` of `N(F)` and `C̄` of `N̄(F)` such that, for
  every smooth representation, `V^K_0` is the kernel of the average `e_C` on `V^K` and
  `V^K_*`, viewed in `V`, is the range of `e_K ∘ e_{C̄}`.

## The implemented proof

Write `N(F) = pointImage (n ≫ p)`, `M(F) = pointImage (m ≫ p)` and
`N̄(F) = pointImage (nbar ≫ pbar)`.

* *Abstract group facts.* `N(F)` and `N̄(F)` are closed, by `isClosed_pointImage_comp` with
  the closed-subgroup fields of `IsParabolicSubgroup` and
  `LeviSubgroup.IsGeometricUnipotentRadical`. `M(F)` normalizes `N(F)`
  (`pointImage_le_normalizer p m n hn`) and `N̄(F)` (`pointImage_le_normalizer pbar mbar nbar
  hnbar`, rewritten along `mbar ≫ pbar = m ≫ p`).
* *Uniform stabilization for every central contraction.* For every `M(F)`-central `g'` with
  the contraction conditions, the theorem `representedUniformCompressionStabilization` of
  module `Langlands.Representation.Exponents.RepresentedUniformCompressionStabilizationProof`,
  applied to the same parabolic data, `K` and `g'`, gives an exponent with the stationary
  power chains and the splitting (its first two clauses).
* *Bound.* The rational-point group is second countable
  (`RationalPointFamily.reductiveRationalPoint_secondCountable`). Its coset space `G(k)/K` is
  discrete, as `K` is open, and separable, hence countable. So
  `Jacquet.fixedVectorsSeparatedByIrreducibles` applies: a natural family of endomorphisms of
  the `K`-fixed vectors that vanishes on every irreducible smooth representation vanishes on
  every smooth representation. The lemma `Jacquet.stabilization_bound_of_separation` applies
  this to the natural endomorphism given by the projection onto the kernel supremum along the
  stable image followed by the `c`-th power of the compressed action. On an irreducible
  representation `V^K` has finite rank at most `c`, so the `c`-th power kills the kernel
  supremum and this endomorphism vanishes. Its vanishing on all smooth representations, with
  the splitting given by the uniform stabilization for `g`, gives the range and kernel
  equalities for every `s ≥ c`.
* *Remarks 1 and 2.* `Jacquet.remarks_of_uniformStabilization` takes the closedness and
  normalizer facts and the uniform stabilization for every central contraction. For Remark 1
  it identifies the kernel suprema of `g` and `g'` with the kernel of the fixed Jacquet map
  (`Jacquet.powerKernelSup_eq_of_iwahoriContraction`). The product `g * g'` is again an
  `M(F)`-central contraction, and `Jacquet.stableImage_eq_of_iwahoriContraction` uses the
  splittings for `g`, `g'` and `g * g'` to identify the two stable images. For Remark 2, at
  the uniform exponent `b` for `g`, it takes `C = g^{-b} K g^b ∩ N(F)` and
  `C̄ = g^b K g^{-b} ∩ N̄(F)` (`Jacquet.conjugateOpenSubgroup`). The kernel of the `b`-th power
  of the compressed action is the kernel of `e_C` on `V^K`, and its range, viewed in `V`, is
  the range of `e_K ∘ e_{C̄}`; at `b` these are `V^K_0` and `V^K_*`.
