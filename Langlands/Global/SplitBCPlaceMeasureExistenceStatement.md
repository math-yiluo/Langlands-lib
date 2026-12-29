# Compatible place measures for the same-Levi intertwining integrals of split `Sp_{2n}` and `SO_{2n+1}`

Module `Langlands.Global.SplitBCPlaceMeasureExistenceStatement`, namespace
`Langlands.Global.ClassicalMatrixModel`. The module states one proposition,
`SplitBCPlaceMeasureExistenceStatement`, without proof.

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic groups*,
§2.3.

- p. 82: the local unnormalized operator `J_{P'|P}(π_λ)` is the continuation of an integral over
  `N_{P'}(F) ∩ N_P(F) \ N_{P'}(F)` (2.3.7), against the invariant measure given by the Chevalley
  basis of the standard splitting and the Haar measure on `F` that is self-dual for `ψ_F`.
- p. 85: (2.3.13) writes the global operator as `M_{P'|P}(π̇_λ) = r_{P'|P}(π̇_λ) R_{P'|P}(π̇_λ)`,
  with `R_{P'|P}(π̇_λ) = ⊗_v R_{P'|P}(π̇_{v,λ})` (2.3.14) and `r_{P'|P}(π̇_λ) = ∏_v r_{P'|P}(π̇_{v,λ})`.
  Arthur notes that the measures and additive characters of the local factors can be chosen
  compatibly with the global objects. The reason is Tate's fact [T1, (3.3)]: if every `ψ_{F_v}` is
  the component of one nontrivial character `ψ_F` of `𝔸/F`, the product of the self-dual measures
  on `𝔸` is self-dual for `ψ_F` and gives `𝔸/F` volume `1`.

Since `R_{P'|P}(π̇_{v,λ}) = r_{P'|P}(π̇_{v,λ})^{-1} J_{P'|P}(π̇_{v,λ})` (2.3.8), (2.3.13)–(2.3.14) rest
on the integral factorization `M_{P'|P}(λ) = ⊗_v J_{P'|P,v}(λ)` for `Re λ` in the region of
absolute convergence, with measures compatible with the global measure. This module states the
compatibility of measures with one finite place `u` singled out: the global measure of the
intertwining integral is the iterated product of Arthur's local measure at `u`, a measure on the
archimedean quotient, and a measure on the quotient at the remaining finite places, the last one
pinned by the volumes of the integral points.

## The objects

The objects are those of `Langlands.Global.SplitBCSameLeviIntertwining` and
`Langlands.Global.SplitBCPlaceIntertwining`:

- `K` is a number field and `G = splitBC K b n` is split `Sp_{2n}` (`b = .sp`) or `SO_{2n+1}`
  (`b = .oddSO`); `c` are cuts with standard Levi `M = standardLevi K b n c`; `e, e'` are chamber
  weights of `c` (`he`, `he'`) with block parabolics `P = P_e`, `P' = P_{e'}`;
- the global measure is that of `sameLeviIntertwiningOperator he he' hK hK'` (Arthur's
  `M_{P'|P}(λ)`): the Haar measure on `N_{P'}(𝔸)` that gives `N_{P'}(K) \ N_{P'}(𝔸)` volume `1`;
- `u` is a finite place, `F` a `p`-adic field and `eF : F ≅ K_u` a ring isomorphism that is
  continuous in both directions; `ι_u = finitePlaceEmbedding F u eF heF heF'` embeds the matrix
  model over `F` into `G(𝔸_K)` at `u`;
- the local chamber parabolics of the labels `-e`, `-e'` of the matrix model over `F` are
  `Q = SplitBC.chamberParabolic F c (fun x => -e x) he.isChamberLabel_neg` and `Q'`. Their
  unipotent radicals are the `K_u`-points of `N_P` and `N_{P'}`
  (`Langlands.Global.SplitBCChamberLocalization`). Arthur's measure on `(N_Q ∩ N_{Q'}) \ N_{Q'}`
  is `splitBCArthurMeasure F b n μF_u Q Q'` for the Haar measure `μF_u` on `F` self-dual for a
  nontrivial character `ψ_u`;
- `mu_inf` and `mu_fin` are Borel measures on `(N_P ∩ N_{P'})(𝔸_∞) \ N_{P'}(𝔸_∞)` and on
  `(N_P ∩ N_{P'})(𝔸^{∞,u}) \ N_{P'}(𝔸^{∞,u})` (`AwayQuotient` for `archimedeanSubgroup K b n` and
  `finiteAwaySubgroup K b n u`);
- `IsFubiniCompatible F u eF heF heF' he he' mu_u mu_inf mu_fin` says that for every measurable
  `f : G(𝔸) → [0, ∞]` invariant under left translation by `N_P(𝔸)`, the global integral of `f`
  equals the iterated integral `∫ ∫ ∫ f(ι_u(n_u) n_∞ n^{∞,u})` against `mu_u`, `mu_inf`, `mu_fin`;
- `IsPinnedAwayMeasure u μF he he' mu_fin` says that `mu_fin` is right invariant, finite on
  compact sets, and gives the image of the integral points the volume
  `∏_{v ≠ u} vol((N_P ∩ N_{P'})(𝒪_v) \ N_{P'}(𝒪_v))`, each factor computed with Arthur's measure for
  `μF v` (`localIntegralVolume`);

## The statement

For all `K, b, n, c, e, e', he, he'`, finite places `u`, primes `p`, `p`-adic fields `F` with `eF`
(continuous in both directions), characters `ψ_u` of `F` with self-dual Haar measures `μF_u`, and
families `ψ v` of characters of `K_v = CompletionPadic.padicField v` (`v` finite) with self-dual
Haar measures `μF v`: if every `ψ v` is the local component
`CuspidalWhittaker.localCharacter K v` of the standard character of `𝔸_K / K`, then there are
`mu_inf` and `mu_fin` with

```
IsPinnedAwayMeasure u μF he he' mu_fin ∧
  IsFubiniCompatible F u eF heF heF' he he' (splitBCArthurMeasure F b n μF_u Q Q') mu_inf mu_fin.
```

The character `ψ_u` at `u` is arbitrary, since `mu_inf` can absorb a constant. The hypothesis on
the family `ψ` is the condition of p. 85 (Tate [T1, (3.3)]) that the local characters are the
components of one character of `𝔸_K / K`. Under it, for almost every `v` the character `ψ v` has
conductor `𝒪_v` and `localIntegralVolume v (μF v) he he'` is `1`, so the product `∏ᶠ` in
`IsPinnedAwayMeasure` is a genuine finite product (a `finprod` with infinite multiplicative support
has the value `1`).

## Remarks

- Arthur allows any nontrivial character of `𝔸_K / K`. The statement takes the standard character
  `CuspidalWhittaker.adelicCharacter K`, whose finite components are
  `CuspidalWhittaker.localCharacter K v`. Every other nontrivial character is `x ↦ ψ(a x)` for some
  `a ∈ K^×`.
- The statement is about measures only: the global measure on `N_{P'}(𝔸)` and the three measures
  are compared on left `N_P(𝔸)`-invariant functions through `IsFubiniCompatible`. The intertwining
  operators and the parameter `λ` do not enter.
