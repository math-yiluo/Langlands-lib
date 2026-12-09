# Joint transports on the two-block open cell

This module evaluates intertwining integrals of joint transports (module `JointRealizationTransport`) over the rectangular open cell of the interchange of two blocks, at all places of a finite family of archimedean fields at once. It does three things. It shows that, for joint transports, left translation of the sections by unitary block scalars is the same as left translation of the points. It defines the open-cell form `openCellIntertwining A` of a two-block intertwining map `A`. It proves that the integral over the open cells of a finite sum of joint transports is the sum of the joint transports, for the permuted joint realization, of the images of the sections under the open-cell forms.

Throughout, `blockShape r t` is the shape with the two blocks `GL_m × GL_n` with `m = r + 1` and `n = t + 1` in `GL_N`, `N = r + t + 2`, and `swapBlocks` is the permutation that interchanges the two blocks. The rectangular open cell consists of the points `w u(X)`, where `w = openCellWeyl K r t` and `u(X) = openCellUnipotent K r t X` for an `n × m` matrix `X`, as in the module `TwoBlockSwapComparison`. The sign block scalar `swapSigns K t` is `diag((-1)^n I_m, I_n)`, and the Library's `openCellWeyl_eq_signed` says `w = swapSigns · w_σ⁻¹`, where `w_σ⁻¹` is the inverse Tits lift `(weylRepresentative K B σ)⁻¹` used by `IsIntertwiningIntegral`.

## Translation by unitary block scalars

These hold for any block shape `B` and any archimedean field `K` (namespace `Langlands.NormalizedIntertwining.Archimedean`). A block scalar `d = B.blockScalar K a` is the diagonal matrix with the scalar `a_b` on the block `b`.

- `blockScalar_mem_unitaryCompact`: if every `a_b` has absolute value `1`, then `d` lies in the maximal compact subgroup `unitaryCompact K N`.
- `slice_mul_left_blockScalar`: the slice `slice B s` at `y` of the left translate `z ↦ f(d z)` is the slice of `f` at `d y`. This holds because `d` commutes with the Levi embedding.
- `leviTensorSlice_translateByBlockScalar`: for a unitary block scalar `d` and a unitary point `k`, the Levi tensor `leviTensorSlice s k` of the translated section `translateByBlockScalar a f` is the Levi tensor of `f` at the unitary point `d k`. Both sides have the same image under the injective map `leviTensorMap`.
- `leviProjection_blockScalar_conj`: conjugation of a parabolic element `p` by `d` does not change its Levi projection, since `d` is central in the Levi subgroup.
- `jointTransport_translateByBlockScalar`: let `Θ` be a joint realization (`IsJointRealization`) and let `a_i` be families of scalars of absolute value `1`, one family at each place `i`. Then

  `jointTransport s Θ (c ⊗ ⨂_i translateByBlockScalar (a_i) (f_i)) g = jointTransport s Θ (c ⊗ ⨂_i f_i) (i ↦ d_i g_i)`, where `d_i = B.blockScalar (𝕜 i) (a_i)`.

  The proof writes `g_i = p_i k_i` (Iwasawa decomposition) and `d_i p_i k_i = (d_i p_i d_i⁻¹)(d_i k_i)`. The parabolic factor `d_i p_i d_i⁻¹` has the same Levi projection as `p_i`, and `d_i k_i` is unitary. Both sides then equal the value given by `jointTransport_tmul_tprod_parabolic` at these factorizations.

## The open-cell form of a two-block intertwining map

- `norm_swapSigns`: the entries of `swapSigns K t` have absolute value `1`.
- `blockScalarTranslation a` is left translation `translateByBlockScalar a` by the block scalar of `a`, as a linear map on the induced `K`-finite vectors `inducedKFinite π s` (`blockScalarTranslation_apply`).
- `openCellIntertwining A` (definition): for an intertwining map `A` from `inducedKFinite π s` to the induced `K`-finite vectors of the permuted blocks with the permuted parameter (an `InducedMap` for `swapBlocks`), it is the linear map `A ∘ blockScalarTranslation (swapSigns K t)`. So `openCellIntertwining A f = A (translateByBlockScalar (swapSigns K t) f)` (`openCellIntertwining_apply`).
- `integral_openCell_eq_openCellIntertwining`: if `A` is given by the intertwining integral for a Haar measure `μ` (`IsIntertwiningIntegral μ swapBlocks π s A`), then for every section `f` and every point `g`,

  `∫ f(w u(X) g) dX = (openCellIntertwining A f)(g)`,

  where `X` runs over the `n × m` matrices with the entrywise product measure `rectangularMeasure μ n m`. This is the Library's `integral_openCell_eq_intertwiningIntegral` written with the definition.

## The open-cell integral of joint transports

`integral_sum_jointTransport_openCell` works over a finite index type `ι` of places with archimedean fields `𝕜 i`, blocks `π i` of shape `blockShape r t`, parameters `s i`, Haar measures `μ i` with `μ i` σ-finite, and a linear map `Θ` on joint coefficients with values in functions of joint Levi points. Its hypotheses are:

- `RealizationTransportStatement`, the Library's statement that, when its integrand is integrable at every point, the intertwining integral of a transport through a Levi realization is the transport, through the permuted realization, of the image of the section (taken as a hypothesis);
- `IsJointRealization Θ`;
- every block `π i k` has an admissible `(𝔤, K)`-module (`IsAdmissibleGKModule`);
- intertwining maps `A i` with `IsIntertwiningIntegral (μ i) swapBlocks (π i) (s i) (A i)` at every place;
- slot integrability `IsSlotIntegrable μ swapBlocks s Θ`;
- finitely many vectors `c j ∈ W` and families of sections `f j i`, a point `g = (g_i)_i`, and integrability of the summed integrand below for the product over `i` of the measures `rectangularMeasure (μ i) n m`.

Its conclusion is

`∫ Σ_j jointTransport s Θ (c j ⊗ ⨂_i f j i) (i ↦ w_i u(X_i) g_i) dX = Σ_j jointTransport (σ s) (jointPermuted swapBlocks Θ) (c j ⊗ ⨂_i openCellIntertwining (A i) (f j i)) g`,

where `X = (X_i)_i` runs over families of `n × m` matrices, `w_i u(X_i)` is the open cell over `𝕜 i`, and `σ s` is the family of permuted parameters `permutedParameter swapBlocks (s i)`.

The proof changes variables by the product over the places of the measure-preserving equivalences `inversionRectangle`, which read the inversion coordinates of `swapBlocks` as `n × m` matrices (`measurePreserving_inversionRectangle`, `measurePreserving_pi`). At a point `x` of the inversion coordinates, `openCellWeyl_eq_signed` and `openCellUnipotent_eq_inversionRadical` give `w u(X) g = swapSigns · (w_σ⁻¹ n_σ(x) g)`. By `jointTransport_translateByBlockScalar` and `norm_swapSigns`, the integrand at `x` is the integrand of the intertwining integral of the joint transports of the translated sections `translateByBlockScalar (swapSigns (𝕜 i) t) (f j i)`. The multi-place law `integral_sum_jointTransport` (module `JointRealizationTransport`) then evaluates that integral.

## Mathematical origin

The context is C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989). In §II.1, pp. 643–644, the induced sections are described in the compact picture, and the global normalization factors are products of local factors. The opening of §III.1, pp. 649–650, before Lemma III.1, writes the global intertwining operator on sections that are spherical outside a finite set of places as a finite product of normalized local intertwining operators. The local archimedean operator here is the Library's intertwining integral `IsIntertwiningIntegral`, built with the inverse Tits lift. It is an archimedean analogue of the nonarchimedean two-block integral of F. Shahidi, *Fourier transforms of intertwining operators and Plancherel measures for GL(n)*, Amer. J. Math. 106 (1984), (0.1), p. 72. The open-cell form `openCellIntertwining` is a derived device. It is the same integral taken with the representative `openCellWeyl` instead of the inverse Tits lift, and the two representatives differ by the central sign block scalar `swapSigns`. The statements of this module are derived from the Library's one-place comparison (`TwoBlockSwapComparison`) and the multi-place transport law `integral_sum_jointTransport`. [Original article](https://doi.org/10.24033/asens.1595)
