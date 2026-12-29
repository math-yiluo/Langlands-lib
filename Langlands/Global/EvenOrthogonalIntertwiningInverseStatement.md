# Langlands' functional equation `M_{P|P'} M_{P'|P} = 1` for quasi-split even orthogonal groups

Module `Langlands.Global.EvenOrthogonalIntertwiningInverseStatement`, namespace
`Langlands.Global.EvenOrthogonalGroupScheme`. The module states one proposition,
`EvenOrthogonalIntertwiningInverseStatement`, without proof. It is the even orthogonal
counterpart of `SplitBCIntertwiningInverseStatement` (module
`Langlands.Global.SplitBCIntertwiningInverseStatement`), with the same formulation.

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic groups*,
§2.3, p. 85, equation (2.3.12): for parabolics `P, P', P'' ∈ 𝒫(Ṁ)` of the global group `Ġ`,
Langlands' functional equation takes the form
`M_{P''|P}(π̇_λ) = M_{P''|P'}(π̇_λ) M_{P'|P}(π̇_λ)` (Arthur refers to [A3, §1]). The case
`P'' = P`, together with `M_{P|P}(π̇_λ) = 1`, is the inverse form
`M_{P|P'}(π̇_λ) M_{P'|P}(π̇_λ) = 1`, which this module states. In the Library's general
framework (Bernstein–Lapid, Theorem 2.3 (5)) this relation is the cocycle relation
`IntertwiningCocycleStatement` (module `Langlands.Global.AdelicIntertwiningCocycleStatement`)
for `Q'' = P`, `w = w' = 1` and the identity of `M`.

## The objects

The objects are those of `Langlands.Global.EvenOrthogonalSameLeviIntertwining`:

- `K` is a number field (with `2 ≠ 0` as an explicit instance argument), `d ∈ Kˣ`, and
  `G = groupScheme K m d True` (the group `evenSO K m d` of the module
  `Langlands.Global.EvenOrthogonalGroupScheme`) is the special orthogonal group of the Gram
  matrix `gram K m d`, the quasi-split `SO_{2m+2}` of discriminant `d`, split exactly when `d`
  is a square. The determinant cut is fixed to `True`; the full orthogonal group
  (`sl = False`) is not connected and is not considered;
- `c` are cuts with standard Levi `M = standardLevi K m d True c`;
- `e, e'` are chamber weights of `c` (`he : IsChamberWeight K m d True c e`, `he'`), with
  block parabolics `P = chamberParabolic K m d True e` and
  `P' = chamberParabolic K m d True e'`. Their unipotent radicals are `chamberUnipotentHom`,
  the Levi inclusions `chamberLeviHom he`, `chamberLeviHom he'`, and the Levi projections
  `chamberLeviProjection`;
- `M_{P'|P}(λ)φ (g)` is `sameLeviIntertwiningOperator he he' hK hK' φ λ g`;
- `M_{P|P'}(μ)ψ (g)` is `sameLeviIntertwiningOperator he' he hK' hK ψ μ g`;
- `λ ∈ X^*(P) ⊗ ℂ` corresponds to `λ' = weylParameter (chamberLeviHom he) (𝟙 _)
  (chamberLeviProjection he') λ ∈ X^*(P') ⊗ ℂ`, the restriction of characters along
  `P' → M → P`. This is the same point of `a_{M,ℂ}^*` viewed from `P'`.

## The statement

`EvenOrthogonalIntertwiningInverseStatement` says: for all `K` (with `NeZero (2 : K)`),
`m, d, c, e, e'`, chamber weight proofs `he, he'`, commutative group schemes `A, A'`, an
instance `IsAffineHom (groupScheme K m d True).X.hom`, and

- parabolic root presentations `r` of `(chamberParabolicHom K m d True e, chamberLeviHom he)`
  along `a : A → M` and `r'` of `(chamberParabolicHom K m d True e', chamberLeviHom he')` along
  `a'`, with the monomorphism and finite relative Weyl group instances and split tori
  `hA, hT, hA', hT'` that the cocycle relation uses (they define the regions where `Re λ` is sufficiently regular through
  `ParabolicRootPresentation.IsRegularParameter`);
- the structural hypotheses
  `IsConnectedReductive (groupScheme K m d True)`,
  `IsParabolicSubgroup (chamberParabolicHom K m d True e)`,
  `IsRationalLeviSubgroup (chamberLeviHom he)`,
  `IsIso (subgroupMultiplication (chamberLeviHom he) (chamberUnipotentHom K m d True e))`
  (`M ⋉ N_P ≅ P`), and `LeviSubgroup.IsGeometricUnipotentRadical` for
  `chamberUnipotentHom K m d True e` and `chamberUnipotentHom K m d True e'`;
- a subgroup `𝒦` of `G(𝔸_K)` with `IsIwasawaCompact` for `P` and `P'` (`hK`, `hK'`), a matrix
  representation `rho` with `IsClosedSubgroup rho`, smoothness data `hsmooth`, `hcalc`, and
  `IsMaximalCompactSubgroup K G 𝒦`;
- `φ : G(𝔸_K) → ℂ` with `IsAutomorphicFunctionOn` for the subgroup
  `parabolicQuotientSubgroup` of `(P, N_P, M)` (left invariance under `N_P(𝔸) M(K)`, the
  automorphic-form conditions relative to `𝒦` and `rho`);
- `k`, functions `ψ i` automorphic for `(P', N_{P'}, M)`, coefficients `coeff i` meromorphic in
  coordinates on `D` (`IsMeromorphicInCoordinatesOn`), and some `R` such that
  `M_{P'|P}(λ)φ (g) = ∑ i, coeff i λ * ψ i g` for all `λ` with `r.IsRegularParameter hA hT R λ`
  and all `g`;
- `k'`, functions `χ j` and coefficients `coeff' i j` meromorphic in coordinates on `D'` such that
  for each `i` there is `R` with `M_{P|P'}(μ)(ψ i) (g) = ∑ j, coeff' i j μ * χ j g` for all `μ`
  with `r'.IsRegularParameter hA' hT' R μ` and all `g`;

then for every `λ ∈ D` with `λ' ∈ D'` and every `g ∈ G(𝔸_K)`,

```
∑ i, coeff i λ * ∑ j, coeff' i j λ' * χ j g = φ g.
```

The left side is the meromorphic continuation of `M_{P|P'}(λ') M_{P'|P}(λ) φ (g)`. So the
composite of the continued operators is the identity on `𝒜_P`.

## Hypotheses that are facts about `G`

The structural hypotheses are standard facts about the quasi-split groups `SO_{2m+2}` over a
field of characteristic zero: `G` is connected reductive, the block parabolic of a chamber weight
is a parabolic subgroup with Levi decomposition `P = M ⋉ N_P`, and its block unipotent subgroup
is its unipotent radical. The statement takes them as hypotheses, as the Library's statements take
`IsConnectedReductive` for fixed groups such as `GL_n`. This module does not prove them. The
presentations `r, r'` (with the split torus hypotheses) and the subgroup `𝒦` are data that enter
the hypotheses on the expansions; the conclusion does not depend on them.

## Remarks

- The coefficient formulation follows `IntertwiningCocycleStatement`. The operators are
  integrals that converge for `Re λ` sufficiently regular. Their meromorphic continuation is
  expressed by finite expansions with meromorphic coefficients, and the identity is asserted on
  the domains `D`, `D'` of the coefficients.
- Only flags without wing are covered, as in
  `Langlands.Global.EvenOrthogonalSameLeviIntertwining`.
- Edge cases: if `M = G` (no general linear blocks), then `P = P' = G`, `N_P` is trivial, and
  the statement reduces to `M_{G|G}(λ) = 1`. The parameter `λ'` is the restriction along
  `P' → M → P` because `P` and `P'` share the Levi `M` (Weyl element `1`).
