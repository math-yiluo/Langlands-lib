# The invariants at `∞` of a complex on the affine line through its local monodromy

Module `Langlands.Correspondence.Laumon.InfinityRankInvariants`.

The module `FourierRanks` defines signed invariants at the end `∞` of the affine line
`A = fourierLine k` as alternating sums over the cohomology degrees `n`, for example
`s_∞(K) = infinitySwan k ℓ K = Σ_n (-1)ⁿ s((𝓗ⁿK)_{η_∞})`. Laumon (1987, (2.3.1)–(2.3.1.1),
pp. 157–159) works with a perverse `K` and with the local monodromy `F_{η_∞}` of `F = 𝓗⁻¹K`
alone. This module proves the translation between the two. When the local monodromy of `𝓗ⁿK`
at `∞` vanishes for `n ≠ -1`, every signed invariant is minus the corresponding invariant of
`V = (𝓗⁻¹K)_{η_∞}`. The module also computes the invariants of `K ⊗ Lψ(ax)` through the twist
of `V` by a character, and compares invariants over `k` and over a finite extension `k₁`.

The comparisons with sheaf-theoretic quantities enter as hypotheses, namely the statements
`InfinityMonodromyRankStatement` and `FourierKernelTwistStatement` (module
`FourierRankComparisons`) and `InfinitySlopeBaseChangeStatement` (module
`InfinityMonodromyProperties`). This module does not prove them. The vanishing outside degree
`-1` is also a hypothesis, `hK`. For perverse `K` it is `PerverseInfinityDegreeStatement`.

## Notation

`k` is a finite field, `ℓ` a prime different from its characteristic and `E = PadicAlgCl ℓ`.
Complexes are objects of `Dᵇc(A)⟦Λ⟧` with `Λ = Profinite.padicAlgClRingObj ℓ`.
`infinityMonodromy k ℓ K n` is the local monodromy `(𝓗ⁿK)_{η_∞}`, a representation of
`Gal(k((1/x))^sep/k((1/x)))`. The slope summands and Swan conductor are taken with
`f = MonoidHom.id _`. `V_μ` is the slope-`μ` summand of `V = (𝓗⁻¹K)_{η_∞}`. The signed invariants
of `FourierRanks` are `r(K) = genericRank`, `r_I(K) = infinitySlopeRank k ℓ K I`,
`s_I(K) = infinitySlopeSwan k ℓ K I`, `s_∞(K) = infinitySwan k ℓ K` and the twisted slope-one
Swan conductor `slopeOneTwistedSwan k ℓ K ψ a`. `slopeOneSwan f χ V` (module `SlopeLineTwist`)
is `s(V_1 ⊗ L)` computed in the twist of `V` by `χ`.

## Contents

**Signs and slope sums.** `finsum_negOnePow_eq_neg_real` and `finsum_negOnePow_eq_neg_int`:
a sum `Σ_n (-1)ⁿ g(n)` whose terms vanish for `n ≠ -1` is `-g(-1)`.
`finsum_eq_Iio_add_one_add_Ioi` splits a finitely supported sum over `ℝ` at `1`.
`finsum_mem_Ico_eq_Iio` replaces `[0, 1[` by `]-∞, 1[` for a function that vanishes on negative
reals. `intCast_finsum_mem` casts a finitely supported integer sum to `ℝ`.

**Zero-dimensional representations.** If `dim A = 0`, then all slope summands have dimension
`0` (`finrank_slopeSummand_eq_zero_of_finrank`), `s(A) = 0` (`ladicSwan_eq_zero_of_finrank_eq_zero`) and
`slopeOneSwan f χ A = 0` (`slopeOneSwan_eq_zero_of_finrank_eq_zero`).

**Slope sums of a continuous representation with a finite model.** Under the hypotheses of
`slopesExact` (module `SlopesProof`), the representation is the internal direct sum of its slope
summands. So `dim V = Σ_μ dim V_μ` (`finrank_eq_finsum_slopeSummand`, by
`finrank_eq_finsum_of_isInternal`), only finitely many `V_μ` are nonzero
(`finite_support_finrank_slopeSummand`), and both sums split at the slope `1`:

`dim V = Σ_{μ<1} dim V_μ + dim V_1 + Σ_{μ>1} dim V_μ`  (`finrank_eq_Iio_add_one_add_Ioi`),

`s(V) = Σ_{μ<1} μ dim V_μ + dim V_1 + Σ_{μ>1} μ dim V_μ`  (`ladicSwan_eq_Iio_add_one_add_Ioi`).

**The Galois group of `k((t))`.** `laurentSeries_residue_natCast_ne_zero`: `ℓ` is nonzero in the
residue field `k` of `k((t))`. `isEmbedding_galoisId` and `le_range_galoisId`: the identity of
`Gal(k((t))^sep/k((t)))` is an embedding whose range contains every subgroup. These are the side
conditions of `slopesExact` and `SwanOneTensorStatement` for `f = MonoidHom.id _`.

**Degree `-1`.** Assume `hK`: `dim (𝓗ⁿK)_{η_∞} = 0` for `n ≠ -1`. Then

- `r_I(K) = -Σ_{μ ∈ I} dim V_μ` (`infinitySlopeRank_eq_neg_of_concentrated`);
- `s_I(K) = -Σ_{μ ∈ I} μ dim V_μ` (`infinitySlopeSwan_eq_neg_of_concentrated`);
- `s_∞(K) = -s(V)` (`infinitySwan_eq_neg`);
- `r(K) = -dim V`, assuming also `InfinityMonodromyRankStatement`, which identifies
  `dim (𝓗ⁿK)_{η_∞}` with the generic rank of `𝓗ⁿK` (`genericRank_eq_neg_finrank`).

**Constant extension.** For a finite extension `k₁` of `k` and `K_{k₁} = fourierBaseChange k ℓ
k₁ K`, `InfinitySlopeBaseChangeStatement` gives equal slope dimensions. Hence
`r_I(K_{k₁}) = r_I(K)`, `s_I(K_{k₁}) = s_I(K)` and `s_∞(K_{k₁}) = s_∞(K)`
(`infinitySlopeRank_fourierBaseChange`, `infinitySlopeSwan_fourierBaseChange`,
`infinitySwan_fourierBaseChange`). `finrank_infinityMonodromy_fourierBaseChange` gives equal
dimensions of the local monodromies, when both are continuous with finite models: each
dimension is the sum of the slope dimensions.

**Twist by the kernel.** Let `φ` be an isomorphism from the local monodromy at `∞` of the kernel
`Lψ(ax) = fourierFibreKernel k ℓ ψ a` to the character line of a character `χ`.

- `infinityTwistedMonodromyEquiv`: `infinityTwistedMonodromy k ℓ K n ψ a`, the tensor product
  of `(𝓗ⁿK)_{η_∞}` with the local monodromy of the kernel, is isomorphic to the twist of
  `(𝓗ⁿK)_{η_∞}` by `χ` (`tprodLineEquiv`, module `SlopeLineTwist`).
- `infinitySwan_tensor_fourierFibreKernel`: under `hK` and `FourierKernelTwistStatement`, which
  identifies the local monodromy of `𝓗ⁿ(K ⊗ Lψ(ax))` with `infinityTwistedMonodromy`,
  `s_∞(K ⊗ Lψ(ax)) = -s(twist χ V)`.
- `slopeOneTwistedSwan_eq_neg_of_concentrated`: under `hK`, the signed twisted slope-one Swan conductor
  `slopeOneTwistedSwan k ℓ K ψ a` is `-slopeOneSwan (MonoidHom.id _) χ V`. The isomorphism of
  `infinityTwistedMonodromyEquiv` maps `V_1 ⊗ L` onto `V_1` (`map_tprodLineEquiv_range`), and
  it preserves the dimensions of intersections with slope summands
  (`finrank_slopeSummand_inf_of_equiv`, module `SlopeLineTwist`). The other degrees contribute
  `0` because their twisted monodromies are zero-dimensional.

## Dependencies

The module imports `Langlands.Correspondence.Laumon.FourierRankComparisons`,
`Langlands.Correspondence.Laumon.InfinityMonodromyProperties` and
`Langlands.Correspondence.Laumon.SlopeLineTwist`. The statements
`InfinityMonodromyRankStatement`, `FourierKernelTwistStatement` and
`InfinitySlopeBaseChangeStatement` appear only as hypotheses of the lemmas that name them.

## Source

G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil*, Publ. Math. IHÉS 65 (1987), 131–210: (2.1.2.4)–(2.1.2.5), p. 152, for slopes and the Swan
conductor; (2.3.1) and Proposition (2.3.1.1) with its proof, pp. 157–159, where the invariants at
`∞` are those of `F_{η_∞}` for `F = 𝓗⁻¹K`.
