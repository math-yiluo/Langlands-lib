# The subgroup `Z_G(A) N`, its inducing representation, and extension from `K` to `G`

The module `Langlands.Representation.RealReductive.InductionExtension` works with a linear real
reductive group `R : RealReductiveGroup 𝔸 G` and a parabolic pair `P : ParabolicPair R`, with
`K = R.maximalCompact`, `Z_G(A) = P.leviSubgroup`, `M = P.zeroLeviSubgroup`, split component
`𝔞 = P.splitPart`, `ρ = P.rho` the half sum of the positive restricted roots counted with the
real dimensions of their root spaces, and nilradical subgroup `N = P.nilradicalSubgroup`.
`σ : HilbertRepresentation P.zeroLeviSubgroup` is a representation of `M` on a Hilbert space
`E = σ.Space` and `ν : P.ComplexDual` a real-linear map `𝔞 →ₗ[ℝ] ℂ`, equivalently a
complex-linear form on the complexification of `𝔞`. These are the conventions of Knapp,
*Representation Theory of Semisimple Groups* (1986), §VII.1, printed p. 168.
`LieRing.ofAssociativeRing` and the normed-ring structures `moduleNormedRing`,
`moduleNormedAlgebra`, `moduleNormedRing_completeSpace` on `𝔸` are local instances, as in the
modules this one imports.

## Definitions

- `inducingSubgroup : Subgroup G`: the preimage under `R.toUnits : G → 𝔸ˣ` of the subgroup
  `P.parabolicUnits = Z_G(A) N_q` of `𝔸ˣ` (module `ParabolicContraction`). Its elements are the
  products `z n`, `z ∈ Z_G(A)`, `n ∈ N`; it is the group `Z_G(A) N = M A N`.
- `toParabolicUnits : inducingSubgroup →* P.parabolicUnits`: the restriction of `R.toUnits`.
- `inducingLevi : inducingSubgroup →* P.leviSubgroup`: `z n ↦ z`, obtained from
  `P.leviPart : parabolicUnits →* leviUnits` (module `ParabolicContraction`) and the
  homeomorphism `R.rangeEquiv` of `G` onto its image in `𝔸ˣ`.
- `inducingRep σ ν : inducingSubgroup →* (E →L[ℂ] E)`:
  `s ↦ exp(ν(H) + ρ(H)) • σ(m)`, where `z = inducingLevi s`, `H = P.splitCoord z ∈ 𝔞` and
  `m = P.zeroLeviPart z ∈ M` (module `ParabolicLanglands`), so that `z = m exp H`. This is the
  representation `σ ⊗ e^{ν + ρ} ⊗ 1` of `M A N`.
- `IsCompactCovariant σ f` for `f : K → E`: `f(k m) = σ(m)⁻¹ f(k)` for all `k ∈ K` and
  `m ∈ K ∩ M`.
- `compactPart g ∈ K`, `inducingPart g ∈ Z_G(A) N`: a choice of factors with
  `compactPart g * inducingPart g = g`.
- `compactExtension σ ν f : G → E`: `g ↦ inducingRep σ ν (inducingPart g)⁻¹ (f (compactPart g))`,
  the formula `(σ ⊗ e^{ν+ρ})(s)⁻¹ f(k)` evaluated at the chosen factorization `g = k s`. For
  arbitrary `f` the value depends on that choice; for `f` with `IsCompactCovariant σ f` it does
  not (`compactExtension_eq`).

## Results

- `isClosed_inducingSubgroup`; `leviSubgroup_le_inducingSubgroup`,
  `nilradicalSubgroup_le_inducingSubgroup`.
- `exists_eq_mul_of_mem_inducingSubgroup`: each `s ∈ Z_G(A) N` is `z n` with `z ∈ Z_G(A)`,
  `n ∈ N`.
- `exists_compact_mul_inducing`: each `g ∈ G` is `k s` with `k ∈ K`, `s ∈ Z_G(A) N`.
- `mem_zeroLeviSubgroup_of_mem_inducing`: `K ∩ Z_G(A) N ⊆ M`.
- `isQuotientMap_compact_mul_inducing`: `(k, s) ↦ k s` is a quotient map
  `K × Z_G(A) N → G`.
- `toUnits_inducingLevi`, `inducingLevi_eq` (if `z n = s` with `z ∈ Z_G(A)`, `n ∈ N`, then
  `inducingLevi s = z`), `continuous_inducingLevi`.
- `splitCoord_one`, `splitCoord_inv`: `splitCoord` sends `1` to `0` and inverses to negatives.
- `inducingRep_apply` (the defining formula); `inducingRep_of_mem`: on `M` the representation
  `inducingRep σ ν` is `σ`; `continuous_inducingRep_apply`: `(s, v) ↦ inducingRep σ ν s v` is
  jointly continuous on `Z_G(A) N × E`.
- `apply_mul_inducing_of_mem_normalizedInductionSmooth`: if
  `F ∈ P.normalizedInductionSmooth σ ν` (module `Induction`), then
  `F(g s) = inducingRep σ ν s⁻¹ (F g)` for all `g ∈ G`, `s ∈ Z_G(A) N`.
- `inducingRep_inv_apply_eq`: for covariant `f`, `k s = k' s'` implies
  `inducingRep σ ν s⁻¹ (f k) = inducingRep σ ν s'⁻¹ (f k')`.
- `compactPart_mul_inducingPart`.
- `compactExtension_eq`: for covariant `f` and `k s = g`,
  `compactExtension σ ν f g = inducingRep σ ν s⁻¹ (f k)`;
  `compactExtension_apply_compact`: `compactExtension σ ν f k = f k` on `K`;
  `compactExtension_mul`: `compactExtension σ ν f (g s) = inducingRep σ ν s⁻¹ (compactExtension σ ν f g)`;
  `continuous_compactExtension`: `compactExtension σ ν f` is continuous when `f` is.

## Proofs

**`Z_G(A) N`.** `mem_parabolicUnits_iff` writes the image of `s` as `z' n'` with `z'` in the
image `P.leviUnits` of `Z_G(A)` and `n' ∈ N_q`; `contractUnits_le_map_nilradicalSubgroup`
(module `ParabolicNilradical`) gives `n' = R.toUnits n` with `n ∈ N`, and injectivity of
`R.toUnits` gives `s = z n` in `G`. Closedness is the closedness of `P.parabolicUnits`
(`isClosed_parabolicUnits`) pulled back by the continuous map `R.toUnits`.

**`G = K · Z_G(A) N` and `K ∩ Z_G(A) N ⊆ M`.** The first is `exists_compact_mul_parabolicUnits`
(module `ParabolicIwasawa`) pulled back to `G`. For the second, `mem_leviUnits_of_mem_compact`
(module `ParabolicContraction`) puts an element of `K ∩ Z_G(A) N` in `Z_G(A)`, and
`sq_eq_one_of_mem_maximalCompact` (module `ParabolicLanglands`) shows `χ(m)² = 1` for every
continuous homomorphism `χ : Z_G(A) → ℝˣ`, which is the condition defining `M` in `Z_G(A)`.

**Quotient map.** The map `(k, s) ↦ k s` is continuous and surjective; it is closed because it
factors as the closed embedding `K × Z_G(A) N → K × G`, the homeomorphism
`T(k, g) = (k, k g)` of `K × G` (with inverse `(k, g) ↦ (k, k⁻¹ g)`) and the projection
`K × G → G`, which is closed since `K` is compact (`isClosedMap_snd_of_compactSpace`). A
continuous closed surjection is a quotient map (`IsClosedMap.isQuotientMap`).

**`inducingRep`.** It is multiplicative because `inducingLevi`, `zeroLeviPart` and `σ` are
homomorphisms and `splitCoord` is additive (`splitCoord_mul`), so the scalar factors multiply
by `exp(a) exp(b) = exp(a + b)`. On `m ∈ M`: `inducingLevi m = m` (`inducingLevi_eq` with
`n = 1`), `splitCoord m = 0` (`splitCoord_of_mem`) and `zeroLeviPart m = m`
(`zeroLeviPart_mul_splitPartExp_of_mem` with `H = 0`). Joint continuity: `s ↦ splitCoord
(inducingLevi s)` is continuous (`continuous_splitCoord`, `continuous_inducingLevi`), linear
forms on the finite-dimensional space `𝔞` are continuous, and `(s, v) ↦ σ(zeroLeviPart
(inducingLevi s)) v` is continuous by the joint continuity of `σ` and `continuous_zeroLeviPart`;
the scalar multiplication of a continuous scalar function and a continuous vector function is
continuous.

**Covariance of smooth vectors.** Write `s = z n` and `z = m exp H` with
`m = zeroLeviPart z`, `H = splitCoord z`. The covariance condition in the definition of
`normalizedInductionSmooth` at the identity covering (`coverN_id`, `coverA_id`) gives
`F(g m exp(H) n) = exp(-(ν(H) + ρ(H))) σ(m)⁻¹ F(g)`, and
`inducingRep σ ν s⁻¹` is the same operator because `inducingLevi s⁻¹ = z⁻¹`,
`splitCoord z⁻¹ = -H` and `zeroLeviPart z⁻¹ = m⁻¹`.

**Extension.** If `k s = k' s'`, then `m = k'⁻¹ k = s' s⁻¹` lies in `K ∩ Z_G(A) N ⊆ M`, so
`k = k' m`, `s' = m s` and, by covariance of `f` and `inducingRep_of_mem`,
`inducingRep σ ν s'⁻¹ (f k') = inducingRep σ ν s⁻¹ (σ(m)⁻¹ f(k')) = inducingRep σ ν s⁻¹ (f k)`.
So for covariant `f` the value of `compactExtension` does not depend on the chosen factors
(`compactExtension_eq`), from
which the value on `K` (`s = 1`) and the covariance under `Z_G(A) N` follow. For continuity,
by the quotient map it suffices that `(k, s) ↦ compactExtension σ ν f (k s) =
inducingRep σ ν s⁻¹ (f k)` is continuous on `K × Z_G(A) N`, which follows from
`continuous_inducingRep_apply`, continuity of inversion and continuity of `f`.

## Source and provenance

Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples* (Princeton,
1986), Ch. VII, §1, defines the induced representation from `MAN` by the covariance
`F(x m a n) = e^{-(ν + ρ) log a} σ(m)⁻¹ F(x)` and passes to the compact picture by restricting
to `K`, using `G = K M A N`; `compactExtension` is the extension in the other direction. The
proofs here are derived from the Library's results named above, by the arguments described.
