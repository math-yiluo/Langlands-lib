# Multiplicity one for a quasicuspidal factor against a factor avoiding its class

Kaplan, Lapid and Zou, §5.4–§5.5 (printed pp. 1070–1071), compute Jacquet-module
multiplicities of products `ρ × X` through weak cuspidal supports. When `ρ` is cuspidal its
weak cuspidal support is the single class `[ρ]`. If no weak cuspidal support of `X` contains
`[ρ]`, the weak cuspidal supports of the two factors are disjoint, so every support matrix of
the pair `(ρ, X)` is diagonal (module `KPSupportMatrixDiagonal`). The support criterion
`KPJacquetInductionSupportCriterionStatement` gives Jordan–Hölder multiplicity one when every
support matrix is diagonal, so the metaplectic tensor product `(ρ ⊗ X)_ω` occurs once in the
normalized Jacquet module of `ρ × X`. This is the multiplicity-one hypothesis needed when a
cuspidal representation is multiplied with a product of segment representations, as in the
proof of Proposition 7.4 of the source.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

## Setting

`K s` is a central `rootsOfUnity n F`-cocycle on `GL_s(F)`; the cover of `GL_s(F)` is the
extension of `(K s).pointwiseMul (determinantTwist H c)`; `D s` gives it the topology of a
local split extension, and `ε` is a faithful character of `rootsOfUnity n F`. The pair `(ρ, X)`
of representations of the covers of `GL_d(F)` and `GL_t(F)` is the family
`blockPairFamily hd ht h ρ X` of the two-block shape `BlockShape.ofPair d t hd ht h` of `N`.
`KPTensorFactorsFor` (module `KPWeakCuspidalSupportUniform`) says that a metaplectic tensor
product determines the weak classes of its factors; `KPJacquetInductionSupportCriterionFor`
(module `KPSupportMatrixDiagonal`) is the support criterion for one family of cocycles.

## Declarations

- `KPAvoidsWeakClass hn hA K H c D ε X x` (definition): no weak cuspidal support `T` of the
  genuine representation `X` of the cover of `GL_t(F)` contains the weak class `x`.
- `IsKPWeakCuspidalSupport.eq_singleton_of_quasicuspidal`: under `KPTensorFactorsFor`, if `ρ`
  is an irreducible quasicuspidal genuine representation of the cover of `GL_d(F)` on which
  the centre acts by a character `ω`, every weak cuspidal support `S` of `ρ` equals
  `{kpWeakClassOf ρ hρ}`.
- `kpWeakCuspidalSupportsDisjoint_pair`: under `KPTensorFactorsFor`, for `ρ` as above and a
  representation `X` of the cover of `GL_t(F)` none of whose weak cuspidal supports contains
  `[ρ]`, the pair `(ρ, X)` has pairwise disjoint weak cuspidal supports
  (`KPWeakCuspidalSupportsDisjoint`).
- `KPJacquetInductionSupportCriterionFor.multiplicityOne_quasicuspidal_pair`: under the
  support criterion and `KPTensorFactorsFor`, for `ρ` as above, `X` irreducible with no weak
  cuspidal support containing `[ρ]`, and `τ` a metaplectic tensor product of `(ρ, X)` for a
  character `ω` of the centre of the cover of `GL_N(F)`, the representation `τ` has
  Jordan–Hölder multiplicity one in the normalized Jacquet module along `(d, t)` of the
  normalized induction of `τ`, and of its opposite normalized induction.

## Proofs

- `IsKPWeakCuspidalSupport.eq_singleton_of_quasicuspidal`: `IsKPQuasicuspidal.oneBlockDatum`
  (module `KPQuasicuspidalWeakSupport`) embeds `ρ` into the normalized induction of a
  quasicuspidal metaplectic tensor product of `(ρ)` along the one-block shape `(d)`, whose
  single block has size `d`; `IsKPWeakCuspidalSupport.eq_of_size_eq` then identifies every
  weak cuspidal support of `ρ` with the multiset of classes of the one-term family `(ρ)`,
  which is `{[ρ]}`.
- `kpWeakCuspidalSupportsDisjoint_pair`: the blocks are `0` (carrying `ρ`) and `1` (carrying
  `X`). For a class `x` in a support of block `0` and in a support of block `1`, the support of
  `ρ` is `{[ρ]}`, so `x = [ρ]` lies in a weak cuspidal support of `X`, contrary to the
  hypothesis; the case with the blocks exchanged is the same.
- `KPJacquetInductionSupportCriterionFor.multiplicityOne_quasicuspidal_pair`: both factors
  are irreducible, the supports are disjoint by the previous theorem, and
  `KPJacquetInductionSupportCriterionFor.multiplicityOne_of_disjoint` applies.
