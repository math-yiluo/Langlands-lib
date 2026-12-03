# The Artin–Schreier kernel near infinity

The module `Langlands.AlgebraicGeometry.ArtinSchreierInfinityKernel` studies the extension by zero
`F = j_! ℒ_ψ(x / z)` on the relative affine line `𝔸¹_{Y₀}`. Here `Y₀` is a scheme with
`c : Y₀ ⟶ Spec k`, `k` is a finite field, `z : Γ(Y₀, ⊤)`, `x` is the coordinate, and
`j : V ⟶ 𝔸¹_{Y₀}` is the open `V = D(z)`. All declarations are in the namespace
`Langlands.AlgebraicGeometry`.

## Definitions

| Declaration | Meaning |
| --- | --- |
| `infinityKernelOpen z` | `V = D(z)` |
| `infinityKernelPoint c z` | the point `x / z : V ⟶ 𝔸¹_k` |
| `infinityKernelLisse c z ψ` | `ℒ_ψ(x / z)`, the pullback of `Etale.artinSchreierSheaf ψ` along `x / z` |
| `infinityKernelSheaf c z ψ` | `F = j_! ℒ_ψ(x / z)`, a sheaf of `T`-modules |
| `infinityKernelOverlap z` | `V₁ = W₁ ∩ V`, as an open of `W₁ = D(x)` |
| `infinityKernelOverlapZeta c z` | the restriction `ζ' : V₁ ⟶ D(r)` of `ζ = z / x` |

General helpers: `lowerShriekBaseChangeIso hsq F : j'_!(g'^* F) ≅ g''^*(j_! F)` for a cartesian
square of open immersions, from the weil-conjectures lemma
`Etale.isIso_openImmersionLowerShriekBaseChangeMap`.
`isLocallyAcyclicAtRelative_of_iso` transports local acyclicity along an isomorphism of sheaves,
given the retract property. `upperStarForgetSheafIso` is the isomorphism
`upperStarForget₂Comparison`.

## Main results

| Declaration | Statement |
| --- | --- |
| `infinityFactorZeta_preimage` | `ζ⁻¹ D(r) = W₁ ∩ V` |
| `isPullback_infinityKernelOverlapZeta` | the square `ζ'`, `V₁ ⟶ W₁`, `D(r) ⟶ 𝔸¹_k`, `ζ` is cartesian |
| `infinityKernelOverlap_point_eq` | on `V₁`, `x / z = 1 / r` as points of `𝔸¹_k` |
| `nonempty_iso_upperStar_infinityKernelSheaf` | `F|W₁ ≅ image e_ψ(κ)` when `ψ(a) - 1` is a unit |
| `isLocallyAcyclicAtRelative_infinityKernelSheaf_of_source` | when `ψ(a) - 1` is a unit for some `a ∈ k`, `𝔸¹_{Y₀} ⟶ Y₀` is locally acyclic relative to `F` at every geometric point of `W₁` |
| `isLocallyAcyclicAtRelative_infinityKernelSheaf_of_open` | for every character `ψ`, `𝔸¹_{Y₀} ⟶ Y₀` is locally acyclic relative to `F` at every geometric point of `V` |

`T` is a finite commutative ring in universe `u + 1` in which `#k` is invertible. The local
acyclicity results take the transport properties of
`Langlands.AlgebraicGeometry.EtaleLocalAcyclicityTransport` as hypotheses.

- The result on `W₁` assumes that `ψ(a) - 1` is a unit of `T` for some `a ∈ k`. It takes the
  retract, source open immersion, finite direct image and universal homeomorphism properties.
- The result on `V` holds for every character `ψ`. It takes only the retract and source open
  immersion properties, and uses that `V ⟶ Y₀` is smooth.

Remark (not formalized here): the unit condition cannot be dropped on `W₁`. For the trivial
character the isotypic component is the constant summand of the Artin–Schreier direct image
(Katz–Laumon (1985), Lemme (2.4.2), article p. 158). Its stalks are nonzero on `W₁ ∖ V`, where
`F` vanishes.

## Proofs, as implemented

**`F` on `W₁`.** `nonempty_iso_upperStar_infinityKernelSheaf` composes:

1. `F|W₁ ≅ (V₁ ⟶ W₁)_!((W₁ ∩ V ⟶ V)^* ℒ_ψ(x / z))`, base change along the square
   `isPullback_morphismRestrict` of the open immersion `W₁ ⟶ 𝔸¹_{Y₀}`;
2. on `V₁`, `ℒ_ψ(x / z) ≅ ζ'^*(w^* ℒ_ψ)` for `w = 1 / r`. This uses the composition
   isomorphisms `Etale.upperStarComp` and the equality `infinityKernelOverlap_point_eq`. That
   equality is proved on coordinates from `t z = x`, `ρ r = 1` and `r x = z`, cancelling the unit
   `z`;
3. base change of `D(r)_!` along the cartesian square `isPullback_infinityKernelOverlapZeta`;
4. `ζ^*` of the isomorphism
   `nonempty_iso_lowerShriek_artinSchreierSheaf_infinityCoverBaseInv` of
   `Langlands.AlgebraicGeometry.ArtinSchreierInfinityCover`;
5. `infinityFactorIsotypicIso` of `Langlands.AlgebraicGeometry.ArtinSchreierInfinityAcyclicity`.

`infinityFactorZeta_preimage` uses `Scheme.preimage_basicOpen_top`, `Scheme.basicOpen_mul` and the
fact that `1 / x` is a unit on `W₁`. `isPullback_infinityKernelOverlapZeta` is
`IsOpenImmersion.isPullback`.

**Local acyclicity on `W₁`.** The source open immersion hypothesis for `W₁ ⟶ 𝔸¹_{Y₀}` reduces
to local acyclicity of `W₁ ⟶ Y₀` relative to the underlying sheaf of `F|W₁`. Since `ψ(a) - 1` is
a unit, `nonempty_iso_upperStar_infinityKernelSheaf` shows that this sheaf is isomorphic to the
underlying sheaf of `image e_ψ(κ)`. The theorem
`isLocallyAcyclicRelative_image_isotypicIdempotent_infinityFactor` of
`Langlands.AlgebraicGeometry.ArtinSchreierInfinityAcyclicity` concludes.

**Local acyclicity on `V`.** The source open immersion hypothesis for `j` reduces to
`V ⟶ Y₀`, relative to `j^* F ≅ ℒ_ψ(x / z)`. This uses the unit of `j_! ⊣ j^*`, an isomorphism.
`ℒ_ψ(x / z)` is locally constant (`Scheme.IsLocallyConstantSheaf.upperStar` and the
weil-conjectures instance `isLocallyConstantSheaf_artinSchreierSheaf`). `V ⟶ Y₀` is smooth.
`isLocallyAcyclicRelative_forgetSheaf_of_smooth` applies.

## Source

N. Katz and G. Laumon, *Transformation de Fourier et majoration de sommes exponentielles*, Publ.
Math. IHÉS 62 (1985), proof of Théorème (2.4.1). Near the point at infinity of the dual line,
with `z` the coordinate at infinity, the extended kernel is `j_! ℒ_ψ(x / z)`.
