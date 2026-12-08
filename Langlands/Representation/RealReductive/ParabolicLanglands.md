# The decomposition `Z_G(A) = M A` of a parabolic pair

The module `Langlands.Representation.RealReductive.ParabolicLanglands` works with a linear
real reductive group `R : RealReductiveGroup 𝔸 G` and a parabolic pair `P : ParabolicPair R`,
with split component `𝔞 = P.splitPart`, centralizer `Z_G(A) = P.leviSubgroup` and
`M = P.zeroLeviSubgroup`, the elements `m ∈ Z_G(A)` with `χ(m)² = 1` for every continuous
homomorphism `χ : Z_G(A) → ℝˣ` (module `Parabolic`). It proves that every `z ∈ Z_G(A)` is
uniquely `z = m exp H` with `m ∈ M` and `H ∈ 𝔞`, that `exp 𝔞` is central in `Z_G(A)`, and
that `z ↦ H` is continuous and additive and `z ↦ m` is a continuous homomorphism.

As in the module `ParabolicContraction`, the normed ring and normed algebra structures
`moduleNormedRing` and `moduleNormedAlgebra` on `𝔸` are local instances (priority 50), and
`LieRing.ofAssociativeRing` is a local instance; no statement depends on these choices.
`B` denotes the positive definite form `involutionTraceForm R.dagger` on `𝔸`.

## Definitions

- `leviLie`: `𝔩 = Z_𝔤(𝔞)`, the elements of `𝔤 = R.lieAlgebra` commuting in `𝔸` with every
  element of `𝔞`. `leviExp X ∈ Z_G(A)` is `exp X` for `X ∈ 𝔩`.
- `charLog χ X = log |χ(exp X)|` for `χ : Z_G(A) →* ℝˣ` and `X ∈ 𝔩`; for continuous `χ`,
  `charLogLinear` is the same map as a linear form on `𝔩`.
- `leviBracket`: the span `[𝔩, 𝔩]` of the elements `V W - W V` with `V, W ∈ 𝔩`.
- `splitProj`: the projection of `𝔸` onto `𝔞` along the `B`-orthogonal of `𝔞`.
- `leviLog z = ½ log (z† z)` for `z ∈ Z_G(A)`, with `log (z† z) = R.logGram z` of the module
  `CartanPolar`; `leviLogLie z` is the same element of `𝔩`.
- `splitCoordAux z = splitProj (leviLog z)` and `splitCoord z`, the same element of `𝔞`: the
  `𝔞`-coordinate `H(z)`. `splitPartExp H ∈ Z_G(A)` is `exp H` for `H ∈ 𝔞`, and
  `splitExp z = splitPartExp (splitCoord z)`.
- `eigenspaceAction hH μ`: for `H ∈ 𝔞`, the homomorphism from `Z_G(A)` to the endomorphisms of
  the `μ`-eigenspace `V` of left multiplication by `H` on `𝔸`, by left multiplication (it
  preserves `V` because elements of `Z_G(A)` commute with `H`). `eigenspaceCharacter hH μ` is
  `z ↦ det (z|_V)`, as a homomorphism `Z_G(A) →* ℝˣ`.
- `zeroLeviPart : Z_G(A) →* M`, `z ↦ z exp(-H(z))`.

## Results

- `isClosed_leviSubgroup`: `Z_G(A)` is closed in `G`. `sq_eq_one_of_mem_maximalCompact`: a
  continuous `χ : Z_G(A) →* ℝˣ` has `χ(k)² = 1` for `k ∈ K ∩ Z_G(A)`, since `|χ(kⁿ)| = |χ(k)|ⁿ`
  (`n ∈ ℤ`) is bounded on the compact set `K ∩ Z_G(A)`.
- `splitPart_le_leviLie`, `lie_mem_leviLie`, `dagger_mem_leviLie`,
  `unitConjugation_mem_leviLie`: `𝔞 ⊆ 𝔩`, and `𝔩` is closed under brackets, under `†` and
  under conjugation by `Z_G(A)`. `leviExp_add_of_commute`, `continuous_leviExp`, and
  `tendsto_leviExp_mul_pow`: the Lie–Trotter formula
  `(exp(X/n) exp(Y/n))ⁿ → exp(X + Y)` in `Z_G(A)`, from
  `Langlands.LinearLieGroup.tendsto_exp_mul_exp_pow`.
- `charLog_smul`, `charLog_add`: for continuous `χ`, `charLog χ` is real-homogeneous (a
  continuous additive map `ℝ → ℝ`) and additive (Lie–Trotter). `charLog_conj`: it is invariant
  under conjugation by `exp(s V)`, `V ∈ 𝔩`. `charLog_lie`: it vanishes on `V W - W V`, the
  derivative at `s = 0` of `s ↦ exp(s V) W exp(-s V)`. `charLog_eq_zero_of_mem_leviBracket`:
  it vanishes on `[𝔩, 𝔩]`.
- `involutionTraceForm_dagger`: `B(x†, y) = B(x, y†)`. `isCompl_orthogonal_involutionTraceForm`:
  every subspace of `𝔸` is complementary to its `B`-orthogonal.
- `mem_leviBracket_of_orthogonal`: a `†`-fixed `Y ∈ 𝔩` that is `B`-orthogonal to `𝔞` lies in
  `[𝔩, 𝔩]`. Writing `Y = Y₁ + Y₂` with `Y₁ ∈ [𝔩, 𝔩]` and `Y₂` orthogonal to `[𝔩, 𝔩]`, the
  bracket `[V, Y₂]` (`V ∈ 𝔩`) lies in `[𝔩, 𝔩]` and is orthogonal to itself, so `Y₂` is central
  in `𝔩`; it is `†`-fixed, hence in `𝔞` by `ParabolicPair.mem_splitPart`, and orthogonal to
  itself.
- `commute_logGram`: an element commuting with `z† z` commutes with `log (z† z)` (continuous
  functional calculus through the matrix representation `AlgebraInvolution.regularMatrix`).
  Hence `leviLog_mem_leviLie`, and with `dagger_leviLog` and `exp_leviLog_mul_self`,
  `mul_leviExp_inv_mem_maximalCompact`: `k = z exp(-Y)` lies in `K` for `Y = leviLog z`.
  `continuous_leviLog`, `continuous_splitCoordAux`: these maps are continuous.
- `mul_splitExp_inv_mem_zeroLeviSubgroup`: `z exp(-H(z)) ∈ M`. It equals `k exp(Y - H(z))`;
  `χ(k)² = 1`, and `Y - H(z)` is `†`-fixed in `𝔩` and `B`-orthogonal to `𝔞`, so lies in
  `[𝔩, 𝔩]`, where `log |χ ∘ exp|` vanishes.
- `iSup_eigenspace_mulLeft_eq_top`: for `†`-fixed `H`, the real eigenspaces of left
  multiplication by `H` span `𝔸`, since it is symmetric for `B`.
  `exp_mul_of_mem_eigenspace_mulLeft`: `exp H · v = e^μ v` on the `μ`-eigenspace.
  `continuous_eigenspaceCharacter` and `coe_eigenspaceCharacter_leviExp`: the character
  `det (z|_V)` is continuous and equals `(e^μ)^{dim V}` at `exp H`.
- `eq_zero_of_leviExp_mem_zeroLeviSubgroup`, `eq_zero_of_splitPartExp_mem`: if `H ∈ 𝔞` and
  `exp H ∈ M`, then `H = 0`. Otherwise left multiplication by `H` is nonzero (`H · 1 = H`), so
  it has an eigenvalue `μ ≠ 0` with eigenspace `V ≠ 0`, and the continuous character
  `det (z|_V)` has square `e^{2 μ dim V} ≠ 1` at `exp H`.
- `splitPartExp_add`, `splitPartExp_zero`, `splitPartExp_neg`, `continuous_splitPartExp`:
  `H ↦ exp H` is a continuous homomorphism from `𝔞` to `Z_G(A)`. `commute_splitPartExp`: its
  image is central in `Z_G(A)`.
- `splitCoord_mul_splitPartExp`: `H(m exp H) = H` for `m ∈ M`, `H ∈ 𝔞`, since
  `m exp H exp(-H(m exp H)) ∈ M` forces `exp(H - H(m exp H)) ∈ M`. Consequently
  `splitCoord_splitPartExp`, `splitCoord_of_mem` (`H(m) = 0` on `M`), `splitCoord_mul`
  (`H(z w) = H(z) + H(w)`), and `continuous_splitCoord`.
- `zeroLeviPart` is a homomorphism because `exp 𝔞` is central and `splitCoord` is additive.
  `continuous_zeroLeviPart`; `zeroLeviPart_mul_splitPartExp`: `z = zeroLeviPart z · exp H(z)`;
  `zeroLeviPart_mul_splitPartExp_of_mem`: `zeroLeviPart (m exp H) = m` for `m ∈ M`, `H ∈ 𝔞`.

## Relation to the literature

Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples* (1986),
§V.5, printed pp. 132–133, writes a parabolic subgroup as `S = MAN` with Lie algebra
`𝔪 ⊕ 𝔞 ⊕ 𝔫` and `𝔪 ⊕ 𝔞 = Z_𝔤(𝔞)`. The module proves the corresponding factorization
`Z_G(A) = M A`, with `exp 𝔞` central and `M ∩ exp 𝔞 = 1`, for the group `M` defined in the
module `Parabolic` by the condition on continuous real characters. The proof is derived: it
uses the polar decomposition `z = k exp Y` of the module `CartanPolar` and the positive trace
form, and does not follow a particular printed argument.
