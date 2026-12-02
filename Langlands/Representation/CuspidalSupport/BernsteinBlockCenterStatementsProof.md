# Noetherianity and indecomposability of Bernstein blocks

Module `Langlands.Representation.CuspidalSupport.BernsteinBlockCenterStatementsProof`,
namespace `Langlands.CuspidalSupport`.

`bernsteinBlockCenterStatements` proves `BernsteinBlockCenterStatements.{uF, uV}` for a
standard family and a cuspidal datum `a` on carriers in `Type (max uF uV)`, with field
universe `uF`. [Statement](BernsteinBlockCenterStatements.md)

- `BernsteinBlockCenterNoetherianStatement` asserts that `CatCenter` of the Bernstein
  block `M(G)_Ω` for the inertial class of `a` is Noetherian (Renard VI.10.4, Corollary).
- `BernsteinBlockIndecomposableStatement` asserts that every decomposition of `M(G)_Ω`
  into two full subcategories, in the sense of A.IX (`Renard.IsCategoryDecomposition`),
  has a factor containing only zero objects (Renard VI.10.4, Remark 3).

## Proof as implemented

The theorem applies `bernsteinBlockCenterStatements_of_centerFunctions.{uF, uV}`
to `bernsteinBlockCenterFunctions.{uF, uV}`, which proves
`BernsteinBlockCenterFunctionsStatement` at the universes of the target (Theorem of
VI.10.4, first sentence, with Remark 1). [Reduction](BernsteinBlockCenterStatementsReduction.md) ·
[Centre description](BernsteinBlockCenterFunctionsProof.md)

The theorem `bernsteinBlockCenterFunctions` identifies the centre of `M(G)_Ω` with the
subalgebra of regular functions on the unramified characters of the Levi that are
constant on association classes of twists of `a`. The reduction identifies this
subalgebra with the one in the VI.7.1 Theorem `bernsteinComponentVariety` by equality of
their carriers. It is a finitely generated `ℂ`-algebra and a domain.

- The subalgebra is Noetherian by Hilbert's basis theorem
  (`Algebra.FiniteType.isNoetherianRing`), and so is the isomorphic centre
  (`isNoetherianRing_of_ringEquiv`).
- A decomposition of the block gives the idempotent central element
  `decompositionIdem`. Its image in the domain is `0` or `1`, so the idempotent is `0` or
  `1` by injectivity of the isomorphism. The idempotent acts as the identity on one factor
  and as zero on the other, so one factor contains only zero objects
  (`Renard.exists_isZero_of_decomposition_of_centerEquiv`).

The axioms used are `propext`, `Classical.choice` and `Quot.sound`.

## Source

David Renard, *Représentations des groupes réductifs p-adiques*, French edition dated
9 July 2026, VI.10.4, Theorem (first sentence), Corollary and Remarks 1 and 3, printed p.212 /
PDF p.218, and VI.7.1, Theorem, printed pp.180–181 / PDF pp.186–187. Renard deduces the
Corollary from the identification of `ℨ_Ω` with the polynomial functions on `Ω`, a quotient
of a complex torus by a finite group. The proof of Remark 3 uses the domain property of
`O(Ω)` to rule out nontrivial central idempotents. The registered source ID is
`renard-2026-representations-groupes-reductifs-padiques`, SHA-256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
