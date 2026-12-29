# Same-Levi global intertwining operators for split `Sp_{2n}` and `SO_{2n+1}`

Module `Langlands.Global.SplitBCSameLeviIntertwining`, namespace
`Langlands.Global.ClassicalMatrixModel`.

## Mathematical content

Let `K` be a characteristic-zero field, `G = splitBC K b n` the split group `Sp_{2n}` or `SO_{2n+1}` over `K`
(module `Langlands.Global.ClassicalMatrixModel`), and fix cuts `c`, with standard parabolic
`P_c = standardParabolic K b n c` and standard Levi `M = standardLevi K b n c`. In the proof of
Proposition 2.3.1 of Arthur, *The endoscopic classification of representations* (§2.3,
pp. 83–86), the global intertwining operators `M_{P'|P}(λ)` compare the parabolics `P, P'` in
`𝒫(M)`, the parabolic subgroups with Levi component `M`. This module describes `𝒫(M)` through
integer weights and specializes the Library's adelic integral for comparison with these operators.

The algebraic definitions work over any field as intersections of the bilinear
isometry scheme with the ambient GL block subgroups. The classical parabolic and
radical interpretations below use compatible chamber weights in characteristic zero.
In characteristic two the odd bilinear equations can give nonsmooth block subgroups.

**Chamber weights.** `IsChamberWeight K b n c e` says that the weights `e : SplitBC.Index b n → ℤ`

1. are compatible with the Gram matrix of `G` (`FormIsometry.IsFormWeight`: `e i + e j = 0`
   whenever the Gram matrix has a nonzero `(i, j)` entry, and `∑ e i = 0` for `SO_{2n+1}`), and
2. have the same level sets as the standard weights `cutWeight b n c` (`e i = e j` iff
   `cutWeight b n c i = cutWeight b n c j`).

The block parabolic of `e` is then a parabolic of `G` whose block Levi is that of the standard
weights, i.e. `M`; its unipotent radical is the block unipotent subgroup of `e`. Conversely the
parabolics of `G` with Levi component `M` correspond to the chambers of `a_M`, and every chamber
contains integer points, so every `P ∈ 𝒫(M)` is the block parabolic of some chamber weight.
Different chamber weights in the same chamber give the same parabolic. The module uses
condition 2 only through the block Levi and does not prove the converse statement.
`isChamberWeight_cutWeight` records that the standard weights are chamber weights.

**Group schemes and morphisms.** For weights `e`:

- `chamberParabolic K b n e` and `chamberParabolicHom K b n e : chamberParabolic K b n e ⟶ G`
  are `FormIsometry.parabolic` and its closed inclusion `FormIsometry.parabolicHom` (abbrevs);
- `chamberUnipotent K b n e` and
  `chamberUnipotentHom K b n e : chamberUnipotent K b n e ⟶ chamberParabolic K b n e` are
  `FormIsometry.unipotent` and its closed inclusion `FormIsometry.unipotentHom` (abbrevs).

For a chamber weight (`he : IsChamberWeight K b n c e`):

- `range_standardLevi_le he`: the points of `M` (embedded in `G` by
  `standardLeviHom K b n c ≫ standardParabolicHom K b n c`) are points of the block parabolic
  of `e`. A point of the block Levi of the standard weights has zero entries `(i, j)` when
  `cutWeight b n c i ≠ cutWeight b n c j`, equivalently `e i ≠ e j`, so it is block upper
  triangular for `e`.
- `chamberLeviHom he : M ⟶ chamberParabolic K b n e` is the resulting factorization
  (`SubgroupFunctor.IsRepresentedBy.liftOfLE`); `chamberLeviHom_comp` says that it composed with
  `chamberParabolicHom` is the inclusion of `M` into `G`, `chamberLeviHom_cutWeight` that for the
  standard weights it is `standardLeviHom K b n c`, and `mono_chamberLeviHom` that it is a
  monomorphism.
- `chamberLeviProjection he : chamberParabolic K b n e ⟶ M` is the Levi projection
  `FormIsometry.leviProjection` of the block parabolic of `e` (the limit at zero of conjugation
  by the cocharacter `t ↦ diag(t ^ e i)`, on points the block diagonal part), followed by the
  identification of the block Levi of `e` with `M`. The identification is a factorization
  through `M`, because the block Levi subgroup functor of `GL` depends only on the level sets of
  the weights (private lemmas `blockLevi_eq`, `range_levi_eq`, `leviToStandard`).
- `chamberLeviHom_comp_chamberLeviProjection he`: `chamberLeviHom he ≫ chamberLeviProjection he
  = 𝟙 M`. The projection is a retraction of the inclusion of `M`.

Instances: `chamberParabolic` and `chamberUnipotent` have affine underlying schemes, the
inclusions `chamberParabolicHom`, `chamberUnipotentHom` and their composite are closed
immersions, and `splitBC K b n` is affine (`isAffine_splitBC`) and locally of finite type over
`Spec K` (`locallyOfFiniteType_splitBC`, a closed subscheme of the smooth `GL`). The adelic
intertwining operator needs these instances.

**Weyl conjugation.** `isWeylConjugation_chamber he he'`: for chamber weights `e, e'` of the same
cuts, the data `(chamberParabolicHom e, chamberLeviHom he, chamberParabolicHom e',
chamberLeviHom he', w = 1, 𝟙 M)` satisfy `IsWeylConjugation` from
`Langlands.Global.AdelicIntertwiningOperator`, since conjugation by `1` is the identity
(`innerIso_one_inv`) and both Levi inclusions compose to the inclusion of `M` into `G`. So the
same-Levi operators are the case `w = 1` of the Library's operators `M(w, λ)`.

**The operator.** For a number field `K`, chamber weights `e, e'` of the cuts `c` (parabolics
`P, P' ∈ 𝒫(M)`), a compact subgroup `𝒦 ≤ G(𝔸_K)` with `P(𝔸)𝒦 = G(𝔸) = P'(𝔸)𝒦` (`hK`, `hK'`, the
Library's `IsIwasawaCompact`), a function `φ : G(𝔸_K) → ℂ`, a parameter
`λ ∈ X^*(P) ⊗ ℂ` (`ComplexCharacterParameter K (chamberParabolic K b n e)`) and `g ∈ G(𝔸_K)`,

```
sameLeviIntertwiningOperator he he' hK hK' φ lam g
  = hK.intertwiningOperator hK' (chamberUnipotentHom K b n e) (chamberLeviHom he)
      (chamberUnipotentHom K b n e') (𝟙 _) (chamberLeviProjection he') 1 φ lam g.
```

Unfolding `IsIwasawaCompact.intertwiningOperator`, this is

```
m_{P'}(g)^{-λ'} · ∫_{(N_{P'}(K) ∩ N_P(𝔸)) \ N_{P'}(𝔸)} φ_λ(n g) dn,
```

where `N_P`, `N_{P'}` are the unipotent radicals, `φ_λ(x) = m_P(x)^λ φ(x)`, `m_P`, `m_{P'}` are the
height functions of the Iwasawa decompositions given by `hK`, `hK'`, the parameter
`λ' ∈ X^*(P') ⊗ ℂ` is `λ` restricted along `P' → M → P` (the Levi projection of `P'` followed by
the inclusion of `M` into `P`), and the Haar measure on `N_{P'}(𝔸)` gives `N_{P'}(K) \ N_{P'}(𝔸)`
volume `1`. For arbitrary `φ` the integral uses representatives chosen by `Quotient.out`
and returns zero for nonintegrable inputs. Left `N_P(𝔸)`-invariance of `φ` makes the
twisted integrand descend. In the domain of absolute convergence, passing to the
quotient by `N_{P'}(𝔸) ∩ N_P(𝔸)` then integrates over a fiber of volume one for
compatible measures (Mœglin–Waldspurger, *Spectral Decomposition and Eisenstein Series*,
II.1.6, pp. 87–88).

Arthur §2.3, p. 84 defines `M_{P'|P}` on induced automorphic representations by
analytic continuation of the tensor product of local operators. Identifying this
integral on suitable induced sections with that product in its convergence region,
and continuing it, are separate steps. The zero convention has no role in continuation.

## Implementation notes

- Factorizations through subgroup schemes use `SubgroupFunctor.IsRepresentedBy.liftOfLE` with the
  representing pair `⟨mono, rfl⟩` written out (`IsRepresentedBy F i` is the conjunction
  `Mono i.hom.hom ∧ range i = F`).
- The private lemma `ext_of_comp_mono` cancels a monomorphism of group schemes. It gives
  `chamberLeviHom_cutWeight` and the retraction identity.
- The retraction identity is proved by factoring `chamberLeviHom he` through the block Levi of
  `e` and applying `FormIsometry.leviHom_comp_leviProjection`.

## Scope

Only the split families `Sp_{2n}` and `SO_{2n+1}`. The module defines the operators and proves
the structural facts above: the inclusions, the retraction, and the Weyl-conjugation data. It
proves no analytic property of `sameLeviIntertwiningOperator`: no convergence, no functional
equation (2.3.12), no factorization into local operators.
