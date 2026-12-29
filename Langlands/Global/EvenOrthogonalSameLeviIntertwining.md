# Levi projections and same-Levi global intertwining operators for even orthogonal groups

Module `Langlands.Global.EvenOrthogonalSameLeviIntertwining`, namespace
`Langlands.Global.EvenOrthogonalGroupScheme`.

## Mathematical content

Let `K` be a field with `2 ≠ 0`, and let `G = groupScheme K m d sl` be the isometry group scheme
of the Gram matrix `gram K m d` (the matrix of `EvenOrthogonal.MatrixModel.gramUnit m d`),
cut by the determinant when `sl` holds (module `Langlands.Global.EvenOrthogonalGroupScheme`). For
`sl = True` this is the quasi-split special orthogonal group `SO_{2m+2}` of the local matrix
model `EvenOrthogonal.MatrixModel.points m d`. For cuts `c : EvenOrthogonal.Cuts m`, the standard
parabolic, Levi and unipotent subgroup schemes `standardParabolic K m d sl c`,
`standardLevi K m d sl c` and `standardUnipotent K m d sl c` are the block subgroup schemes of the
weights `ClassicalMatrixModel.cutWeight .sp (m + 1) c.widen` (flags without wing).

In the proof of Proposition 2.3.1 of Arthur, *The endoscopic classification of representations*
(§2.3, pp. 83–86), the global intertwining operators `M_{P'|P}(λ)` compare the parabolics
`P, P'` in `𝒫(M)`, the parabolic subgroups with Levi component `M`. The module first gives the
Levi projection of the standard parabolic. It then describes parabolics with the standard Levi
`M` through integer weights and specializes the Library's adelic integral for comparison
with `M_{P'|P}(λ)`. This is the same construction as for split `Sp_{2n}` and `SO_{2n+1}`
(modules `Langlands.Global.SplitBCLeviProjection` and
`Langlands.Global.SplitBCSameLeviIntertwining`).

**Levi projection of a standard parabolic.**

- `isFormWeight_cutWeight K m d sl c`: the weights `cutWeight .sp (m + 1) c.widen` are compatible
  with the Gram matrix in the sense of `FormIsometry.IsFormWeight`. The Gram matrix is the
  monomial matrix of the permutation `pairPerm m`, so its nonzero entries are at the pairs
  `(pairPerm m j, j)`. Off the two middle coordinates `mid m`, `mid' m`, `pairPerm m j = j.rev`
  and the label of `j.rev` is the negative of the label of `j` (`SplitBC.cutLabel_isSelfDual`).
  `pairPerm m` fixes the middle coordinates, and the widened labels vanish there
  (`cutLabel_widen_mid`, `cutLabel_widen_mid'`). So the two weights add up to zero in every
  case. Reindexing the sum of the labels by `Fin.rev` shows that the weights sum to zero, which
  is what the determinant cut requires.
- `standardLeviProjection K m d sl c : standardParabolic K m d sl c ⟶ standardLevi K m d sl c`
  is `FormIsometry.leviProjection` for these weights: the limit at zero of conjugation by the
  diagonal cocharacter with exponents `cutWeight .sp (m + 1) c.widen`. On points it is the
  block diagonal part of a matrix (`FormIsometry.pointsEquiv_leviProjection`).
- `standardLeviHom_comp_standardLeviProjection K m d sl c`: the Levi projection restricts to the
  identity on the standard Levi.

**Chamber weights.** `IsChamberWeight K m d sl c e` says that the weights `e : Coord m → ℤ`

1. are compatible with the Gram matrix of `G` (`FormIsometry.IsFormWeight`: `e i + e j = 0`
   whenever the Gram matrix has a nonzero `(i, j)` entry, and `∑ e i = 0` when `sl` holds), and
2. have the same level sets as the standard weights (`e i = e j` iff
   `cutWeight .sp (m + 1) c.widen i = cutWeight .sp (m + 1) c.widen j`).

The block parabolic of `e` is then a parabolic subgroup scheme of `G` whose block Levi is that
of the standard weights, i.e. `M = standardLevi K m d sl c`. Its unipotent radical is the block
unipotent subgroup of `e`. The module uses condition 2 only through the block Levi. It does not
prove that every parabolic with Levi component `M` arises from a chamber weight.
`isChamberWeight_cutWeight` records that the standard weights are chamber weights.

**Group schemes and morphisms.** For weights `e`:

- `chamberParabolic K m d sl e` and `chamberParabolicHom K m d sl e` are
  `FormIsometry.parabolic` and its closed inclusion into `G` (abbrevs);
- `chamberUnipotent K m d sl e` and `chamberUnipotentHom K m d sl e` are
  `FormIsometry.unipotent` and its closed inclusion into `chamberParabolic K m d sl e`
  (abbrevs).

For a chamber weight (`he : IsChamberWeight K m d sl c e`):

- `range_standardLevi_le he`: the points of `M`, embedded in `G` by
  `standardLeviHom K m d sl c ≫ standardParabolicHom K m d sl c`, are points of the block
  parabolic of `e`. A point of the standard block Levi has zero entries `(i, j)` when the
  standard weights of `i` and `j` differ, equivalently `e i ≠ e j`, so it is block upper
  triangular for `e`.
- `chamberLeviHom he : M ⟶ chamberParabolic K m d sl e` is the resulting factorization
  (`SubgroupFunctor.IsRepresentedBy.liftOfLE`). `chamberLeviHom_comp` says that its composite
  with `chamberParabolicHom` is the inclusion of `M` into `G`. `chamberLeviHom_cutWeight` says
  that for the standard weights it is `standardLeviHom K m d sl c`, and `mono_chamberLeviHom`
  that it is a monomorphism.
- `chamberLeviProjection he : chamberParabolic K m d sl e ⟶ M` is the Levi projection
  `FormIsometry.leviProjection` of the block parabolic of `e` (on points the block diagonal
  part), followed by the identification of the block Levi of `e` with `M`. The identification
  is a factorization through `M`, because the block Levi subgroup functor of `GL` depends only
  on the level sets of the weights (private lemmas `blockLevi_eq`, `range_levi_eq`,
  `leviToStandard`).
- `chamberLeviHom_comp_chamberLeviProjection he`:
  `chamberLeviHom he ≫ chamberLeviProjection he = 𝟙 M`. The projection is a retraction of the
  inclusion of `M`.

Instances: `chamberParabolic` and `chamberUnipotent` have affine underlying schemes, and the
inclusions `chamberParabolicHom`, `chamberUnipotentHom` and their composite are closed
immersions. `groupScheme K m d sl` is affine (`isAffine_groupScheme'`) and locally of finite
type over `Spec K` (`locallyOfFiniteType_groupScheme`, a closed subscheme of the smooth `GL`).
The adelic intertwining operator needs these instances.

**Weyl conjugation.** `isWeylConjugation_chamber he he'`: for chamber weights `e, e'` of the same
cuts, the data `(chamberParabolicHom e, chamberLeviHom he, chamberParabolicHom e',
chamberLeviHom he', w = 1, 𝟙 M)` satisfy `IsWeylConjugation` from
`Langlands.Global.AdelicIntertwiningOperator`. Conjugation by `1` is the identity
(`innerIso_one_inv`), and both Levi inclusions compose to the inclusion of `M` into `G`. So the
same-Levi operators are the case `w = 1` of the Library's operators `M(w, λ)`.

**The operator.** Let `K` be a number field. Take chamber weights `e, e'` of the cuts `c`
(parabolics `P, P'` with Levi component `M`), a compact subgroup `𝒦 ≤ G(𝔸_K)` with
`P(𝔸)𝒦 = G(𝔸) = P'(𝔸)𝒦` (`hK`, `hK'`, the Library's `IsIwasawaCompact`), a function
`φ : G(𝔸_K) → ℂ`, a parameter `λ ∈ X^*(P) ⊗ ℂ`
(`ComplexCharacterParameter K (chamberParabolic K m d sl e)`) and `g ∈ G(𝔸_K)`. Then

```
sameLeviIntertwiningOperator he he' hK hK' φ lam g
  = hK.intertwiningOperator hK' (chamberUnipotentHom K m d sl e) (chamberLeviHom he)
      (chamberUnipotentHom K m d sl e') (𝟙 _) (chamberLeviProjection he') 1 φ lam g.
```

Unfolding `IsIwasawaCompact.intertwiningOperator`, this is

```
m_{P'}(g)^{-λ'} · ∫_{(N_{P'}(K) ∩ N_P(𝔸)) \ N_{P'}(𝔸)} φ_λ(n g) dn,
```

where `N_P`, `N_{P'}` are the unipotent radicals, `φ_λ(x) = m_P(x)^λ φ(x)`, and `m_P`, `m_{P'}`
are the height functions of the Iwasawa decompositions given by `hK`, `hK'`. The parameter
`λ' ∈ X^*(P') ⊗ ℂ` is `λ` restricted along `P' → M → P` (the Levi projection of `P'` followed by
the inclusion of `M` into `P`). The Haar measure on `N_{P'}(𝔸)` gives `N_{P'}(K) \ N_{P'}(𝔸)`
volume `1`. For arbitrary `φ`, `Quotient.out` supplies the representative `n`, and
the integral assigns zero to nonintegrable inputs. For left `N_P(𝔸)`-invariant `φ`,
the twist is left invariant too, so the integrand descends. With compatible measures
and absolute convergence, the quotient by `N_{P'}(𝔸) ∩ N_P(𝔸)` gives the same
integral because the extra fiber has volume one (Mœglin–Waldspurger, *Spectral
Decomposition and Eisenstein Series*, II.1.6, pp. 87–88).

Arthur §2.3, p. 84 defines `M_{P'|P}` on induced automorphic representations by
analytic continuation of the tensor product of local operators. Comparison on
induced sections in the domain of convergence needs the appropriate measures
and factorization. This module supplies neither that comparison nor continuation.
The zero convention for the integral makes no assertion about continued values.

## Implementation notes

- Factorizations through subgroup schemes use `SubgroupFunctor.IsRepresentedBy.liftOfLE` with the
  representing pair `⟨mono, rfl⟩` written out (`IsRepresentedBy F i` is the conjunction
  `Mono i.hom.hom ∧ range i = F`).
- In `isFormWeight_cutWeight` the nonzero Gram entry `(i, j)` forces `i = pairPerm m j`, by the
  entry formula `SelfDualBlocks.monomial_apply`; the proof then distinguishes whether `j` is a
  middle coordinate.
- The private lemma `ext_of_comp_mono` cancels a monomorphism of group schemes. It gives
  `chamberLeviHom_cutWeight` and the retraction identity.
- The retraction identity is proved by factoring `chamberLeviHom he` through the block Levi of
  `e` and applying `FormIsometry.leviHom_comp_leviProjection`.

## Scope

The weights record flags without a wing. The Gram matrix has nonzero diagonal entries at the two middle
coordinates, so every weight compatible with it vanishes there, and the two middle coordinates
always lie in the same block. This misses essential wings (`c.last < m`) in the split
case. At `c.last = m`, erasing the wing preserves the connected local parabolic
and Levi, and the full group uses `stableFlag`, which already erases it.
The module defines the operators and proves the
structural facts above: the Levi projections, the inclusions, the retraction, and the
Weyl-conjugation data. It proves no analytic property of `sameLeviIntertwiningOperator`: no
convergence, no functional equation (2.3.12), no factorization into local operators.

## Provenance

The construction specializes `Langlands.Global.AdelicIntertwiningOperator` to the
identity Weyl element and a common Levi. The version for the full orthogonal group
extends this construction to the auxiliary isometry group.
