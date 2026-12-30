# Place factorization of the same-Levi intertwining operators of split `Sp_{2n}` and `SO_{2n+1}`

Module `Langlands.Global.SplitBCPlaceFactorizationStatement`, namespace
`Langlands.Global.ClassicalMatrixModel`. The module states one proposition,
`SplitBCPlaceFactorizationStatement`, without proof. The existence of the compatible measures it
uses is `SplitBCPlaceMeasureExistenceStatement` (module
`Langlands.Global.SplitBCPlaceMeasureExistenceStatement`).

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
absolute convergence, with compatible measures. This module states that factorization for one
finite place `u` singled out: the global integral splits into the local integral at `u` for
Arthur's measure, an integral over the archimedean places, and an integral over the remaining
finite places. The module does not state how these two remaining integrals split further into
local factors.

## The objects

The objects are those of `Langlands.Global.SplitBCSameLeviIntertwining` and
`Langlands.Global.SplitBCPlaceIntertwining`:

- `K` is a number field and `G = splitBC K b n` is split `Sp_{2n}` (`b = .sp`) or `SO_{2n+1}`
  (`b = .oddSO`); `c` are cuts with standard Levi `M = standardLevi K b n c`; `e, e'` are chamber
  weights of `c` (`he`, `he'`) with block parabolics `P = P_e`, `P' = P_{e'}`;
- `M_{P'|P}(λ)φ (x)` is `sameLeviIntertwiningOperator he he' hK hK' φ λ x`. Its measure is the Haar
  measure on `N_{P'}(𝔸)` that gives `N_{P'}(K) \ N_{P'}(𝔸)` volume `1`;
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
- `weylQuotientIntegral θ mu Φ x = ∫ Φ(θ(n) x) dmu(n)` integrates over a quotient of the form
  `(N ∩ N') \ N'`, using a chosen representative of each class.

## The statement

The hypotheses are those of `SplitBCIntertwiningInverseStatement` (module
`Langlands.Global.SplitBCIntertwiningInverseStatement`) that concern `P` and `φ`:

- a commutative group scheme `A`, an instance `IsAffineHom (splitBC K b n).X.hom`, a parabolic root
  presentation `r` of `(chamberParabolicHom K b n e, chamberLeviHom he)` along `a : A → M` with
  its instances and split tori `hA, hT` (they define, through
  `ParabolicRootPresentation.IsRegularParameter`, when `Re λ` is sufficiently regular);
- the structural hypotheses `IsConnectedReductive (splitBC K b n)`,
  `IsParabolicSubgroup (chamberParabolicHom K b n e)`, `IsRationalLeviSubgroup (chamberLeviHom he)`,
  `IsIso (subgroupMultiplication (chamberLeviHom he) (chamberUnipotentHom K b n e))`, and
  `LeviSubgroup.IsGeometricUnipotentRadical` for `chamberUnipotentHom K b n e` and
  `chamberUnipotentHom K b n e'`;
- `𝒦` with `IsIwasawaCompact` for `P` and `P'` (`hK`, `hK'`) and `IsMaximalCompactSubgroup`, a
  matrix representation `rho` with `IsClosedSubgroup rho`, smoothness data `hsmooth`, `hcalc`;
- `φ : G(𝔸_K) → ℂ` with `IsAutomorphicFunctionOn` for `parabolicQuotientSubgroup` of
  `(P, N_P, M)`, that is, `φ ∈ 𝒜_P`.

Further, `u`, `p`, `F`, `eF`, `heF`, `heF'`, `ψ_u`, `μF_u` are as above, and `mu_inf`, `mu_fin`
are any measures with
`IsFubiniCompatible F u eF heF heF' he he' (splitBCArthurMeasure F b n μF_u Q Q') mu_inf mu_fin`.
The quotients carry their Borel σ-algebras. Then there is `R` such that for every `λ` with
`r.IsRegularParameter hA hT R λ` and every `x ∈ G(𝔸_K)`:

```
sameLeviIntertwiningOperator he he' hK hK' φ λ x =
  hK'.heightPower (-λ') x *
    weylQuotientIntegral ι_u (splitBCArthurMeasure F b n μF_u Q Q')
      (weylQuotientIntegral (archimedeanSubgroup K b n).subtype mu_inf
        (weylQuotientIntegral (finiteAwaySubgroup K b n u).subtype mu_fin φ_λ)) x
```

where `λ' = weylParameter (chamberLeviHom he) (𝟙 _) (chamberLeviProjection he') λ` and
`φ_λ = hK.parameterTwist φ λ`. Unfolded, the right side is
`m_{P'}(x)^{-λ'} ∫_{n_u} ∫_{n_∞} ∫_{n^{∞,u}} φ_λ(n^{∞,u} n_∞ ι_u(n_u) x)`. The components at
different places commute, so the integrand is `φ_λ(ι_u(n_u) n_∞ n^{∞,u} x)`. This is the
iterated integral of `IsFubiniCompatible` for `f(y) = φ_λ(y x)`, which is left `N_P(𝔸)`-invariant
because `φ` is.

## Remarks

- For `Re λ` sufficiently regular, the global integral converges absolutely. The statement then
  follows from the measure compatibility by Fubini's theorem. The factorization is asserted for
  every compatible pair, not only for pinned ones. Pinning `mu_fin` as in
  `SplitBCPlaceMeasureExistenceStatement` is an extra condition that fixes its normalization.
- Both statements are about `G(𝔸_K)` and the quotients of unipotent radicals. They say nothing
  about the meromorphic continuation, which (2.3.13) obtains from the normalizing factors.
- The outer integral at `u` uses Arthur's measure of p. 82. Let `Φ` be the function
  obtained after the two integrations away from `u`. If `Φ(ι_u(g)y) = T(f(g))`
  for every `g` with `f` an induced section and `T` a smooth dual test, and
  `J_{Q'|Q}` realizes the local integral for this measure, `weylQuotientIntegral_slice`
  identifies the integral at `ι_u(g)y` with `T((J_{Q'|Q} f)(g))`. The statement
  does not provide that inducing representation, section or test.
