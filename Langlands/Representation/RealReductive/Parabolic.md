# Parabolic pairs of real reductive groups

Module `Langlands.Representation.RealReductive.Parabolic`, namespace
`Langlands.RealReductive`. For a linear real reductive group `R : RealReductiveGroup 𝔸 G`
(module `Langlands.Representation.RealReductive.Basic`) with Lie algebra
`𝔤 = R.lieAlgebra ⊆ 𝔸` (module `Langlands.Representation.RealReductive.LieAlgebra`), the
module defines parabolic pairs and the data attached to them that the intertwining
integrals use: restricted roots, `ρ`, the nilradicals, the subgroups `Z_G(A)` and `M`, Weyl
elements and their length, the complexified dual `𝔞*_ℂ` as a normed complex space, the
translates of the positive cone and the root hyperplanes. All are definitions; the module
proves only that the subsets defined are subgroups and that `M` is stable under
conjugation by Weyl elements.

The Cartan involution of `R` is `θ(X) = -X†`, so `𝔭 = {X | X† = X}` and `𝔨 = {X | X† = -X}`.
The adjoint action is `R.ad g X = g X g⁻¹`, computed in `𝔸` through `R.toUnits`
(`RealReductiveGroup.ad`, with `ad_apply`, `ad_mul`, `ad_one`). The trace form is
`traceForm X Y = Tr_{𝔸/ℝ}(L_{XY})`, where `L_Z` is left multiplication by `Z` on `𝔸`; it is
symmetric and `Ad`-invariant, and for the positive involution `†` it is positive definite on
`𝔭`, hence on every split component.

## Parabolic pairs

`ParabolicPair R` is a structure with fields

- `splitPart : Submodule ℝ 𝔸` (the split component `𝔞`), with `splitPart_le : 𝔞 ⊆ 𝔤`;
- `dagger_eq`: `X† = X` for `X ∈ 𝔞`, so `𝔞 ⊆ 𝔭`;
- `commute`: `XY = YX` for `X, Y ∈ 𝔞`;
- `mem_splitPart`: every `X ∈ 𝔤` with `X† = X` that commutes with every `Y ∈ 𝔤` commuting
  with all of `𝔞` lies in `𝔞`;
- `regular : 𝔸` (the element `H₀`), with `regular_mem : H₀ ∈ 𝔞`;
- `regular_spec`: every `Y ∈ 𝔤` commuting with `H₀` commutes with all of `𝔞`.

Write `𝔩 = 𝔷_𝔤(𝔞)` for the centralizer of `𝔞` in `𝔤`. The first five conditions say
`𝔞 = 𝔷(𝔩) ∩ 𝔭`: `𝔞` lies in `𝔭` and, being commutative, in `𝔷(𝔩)`, and `mem_splitPart` is
the reverse inclusion. The last says the centralizer of `H₀` in `𝔤` is `𝔩`, so no restricted
root of `𝔞` vanishes at `H₀`; `H₀` lies in an open Weyl chamber of `𝔞`, and the chamber
determines the positive roots and the parabolic subalgebra `𝔩 ⊕ 𝔫`. Two pairs with the
same `𝔞` whose regular elements lie in the same chamber have the same positive roots and
give the same parabolic subgroup; the structure records `H₀` and does not identify such
pairs.

Source. Wallach, *Real Reductive Groups I* (1988), §2.2.1–2.2.7, printed pp. 48–51. In
§2.2.1 the standard split component of a reductive Lie algebra is `𝔭 ∩ 𝔷` with `𝔷` its
centre. In §2.2.6 (p. 50), for a subset `F` of the simple restricted roots `Δ₀` of a
maximal abelian `𝔞 ⊆ 𝔭`, `𝔞_F = {H ∈ 𝔞 | μ(H) = 0 for μ ∈ F}`, `M_F` is the centralizer of
`𝔞_F` in `G`, the split component of `M_F` is `A_F = exp 𝔞_F`, and
`𝔫_F = ⊕_{μ ∈ R_F} 𝔤^μ`, with `R_F` the positive roots not vanishing on `𝔞_F`. In §2.2.7
(p. 51) `P_F = M_F N_F` and the pair `(P_F, A_F)` is a parabolic pair. In the proof of the
lemma of §2.2.6 (p. 51) an element `H ∈ 𝔞_F` with `μ(H) > 1` for `μ ∈ Δ₀ - F` is used;
such an `H` is a regular element in the sense of `regular_spec`, and `(𝔞_F, H)` is a
`ParabolicPair`. Knapp, *Representation Theory of Semisimple Groups* (1986), Ch. V, printed
pp. 132–133, describes parabolic subgroups the same way. The structure does not fix a
minimal parabolic: its pairs are all `θ`-stable parabolic pairs, not only the standard
ones `(P_F, A_F)`, which are those containing a fixed minimal one.

## Restricted roots, `ρ` and nilradicals

For a real linear form `α` on `𝔞`:

- `rootSpace α = {Y ∈ 𝔤 | HY - YH = α(H) Y for all H ∈ 𝔞}` (Wallach §2.1.6, printed p. 44;
  Knapp Ch. V, printed p. 132);
- `IsRoot α`: `α ≠ 0` and `rootSpace α ≠ 0`;
- `IsReducedRoot α`: `α` is a root and `α/2` is not;
- `positiveRoots`, `negativeRoots`: the roots with `α(H₀) > 0`, resp. `< 0`;
- `rho = ½ ∑ᶠ_{α > 0} (dim 𝔤_α) α`, the half-sum of the positive roots counted with
  multiplicity (Knapp Ch. VII, printed p. 168; the sum is a finite sum since `𝔤` is finite
  dimensional, and `∑ᶠ` would be `0` otherwise);
- `nilradical = ⨆_{α > 0} 𝔤_α` and `oppositeNilradical = ⨆_{α < 0} 𝔤_α`, the subspaces
  `𝔫` and `𝔫̄`;
- `IsTraceDual α H` for `H ∈ 𝔞`: `traceForm H H' = α(H')` for every `H' ∈ 𝔞`.

Since the trace form is positive definite on `𝔞`, each `α` has exactly one trace dual `H_α`.
For a root `α`, `H_α` is a positive multiple of the vector dual to `α` for the Killing form:
a root vanishes on the centre of `𝔤` and is supported on one simple factor of the derived
algebra, and on `𝔭` of a simple factor the restriction of any invariant symmetric form,
such as the trace form, is a multiple of the restriction of the Killing form (for a complex
simple factor viewed as a real Lie algebra, the invariant forms are the real parts of the
complex multiples of the complex Killing form, which is real on `𝔭`).

## The subgroups `Z_G(A)` and `M`

- `leviSubgroup = {g ∈ G | Ad(g) H = H for H ∈ 𝔞}`, the centralizer `Z_G(A)` of
  `A = exp 𝔞`: Wallach's `M_F` (§2.2.4 and §2.2.6, printed pp. 49–50); `mem_leviSubgroup`
  unfolds it.
- `zeroLeviSubgroup`: the `m ∈ Z_G(A)` with `χ(m)² = 1` for every continuous homomorphism
  `χ : Z_G(A) → ℝˣ`. This is Wallach's `⁰G = {g ∈ G | χ(g)² = 1 for all χ ∈ X(G)}`, with
  `X(G)` the continuous homomorphisms into `ℝ*` (§2.2.2, printed p. 48), for
  `G = Z_G(A)`, i.e. Wallach's `⁰M_F`; it is the group `M` of the Langlands decomposition
  `P = M A N` (Wallach §2.2.7, Lemma (2), printed p. 51). The condition is the one of
  `R.zeroGroup` (module `Langlands.Representation.RealReductive.SplitComponent`); here it
  is stated directly for the topological group `Z_G(A)` instead of `G`.

## Weyl elements and length

- `weylNormalizer`: the `k ∈ K = R.maximalCompact` with `Ad(k) 𝔞 ⊆ 𝔞` and
  `Ad(k⁻¹) 𝔞 ⊆ 𝔞`, i.e. the normalizer `N_K(𝔞)`; `mem_weylNormalizer` unfolds it. Its
  elements represent the Weyl group elements `w` (Wallach §2.1.10, printed p. 47, for a
  maximal abelian `𝔞`; Knapp Ch. VII, printed p. 174).
- `weylAction w : 𝔞 →ₗ[ℝ] 𝔞` is `H ↦ Ad(w)⁻¹ H` (`coe_weylAction`), and
  `weylDual w α = α ∘ Ad(w)⁻¹` and `weylParam w ν = ν ∘ Ad(w)⁻¹` are the actions on real
  and complex linear forms, Knapp's `(wν)(H) = ν(Ad(w)⁻¹ H)` ((7.12), printed p. 174).
- `length w`: the number (`Set.ncard`) of reduced roots `α` with `α(H₀) > 0` and
  `(wα)(H₀) < 0`. For a minimal parabolic the reduced restricted roots form a reduced root
  system `Σ`, and the image of `N_K(𝔞)` in `GL(𝔞)` contains its Weyl group `W(Σ)`. The two
  are equal when `G` is connected, as in Knapp's setting, but not in general: for `O(1,1)`
  there are no roots, while `N_K(𝔞)/Z_K(𝔞)` has order 2. When the class of `w` lies in
  `W(Σ)`, the count is the length `l(w)` of Knapp's Proposition 7.10 (b) and its remarks
  (Ch. VII, printed p. 182). For the other elements, and for a general parabolic, it is the
  same count of reduced roots.
- `conj_mem_leviSubgroup`, `leviConj`: `x ↦ k⁻¹ x k` preserves `Z_G(A)` for
  `k ∈ N_K(𝔞)`, and is an endomorphism of `Z_G(A)`; `conj_mem_zeroLeviSubgroup`: it
  preserves `M`, because composing a continuous character of `Z_G(A)` with it gives a
  continuous character. Knapp's `wσ(m) = σ(w⁻¹ m w)` ((7.12), p. 174) uses this.

## The complexified dual `𝔞*_ℂ`

`ComplexDual P` is the type `↥𝔞 →ₗ[ℝ] ℂ` of real linear maps `𝔞 → ℂ`, which is
`𝔞* ⊗_ℝ ℂ`. It carries the complex vector space structure of linear maps into `ℂ`, and the
norm `NormedAddCommGroup.induced` and `NormedSpace.induced` from `Fin d → ℂ`,
`d = dim 𝔞`, through `ComplexDual.coordinates`, the inverse of
`(Module.finBasis ℝ 𝔞).constr ℂ` (the values on Mathlib's chosen basis). All norms on a
finite-dimensional complex space are equivalent, so the topology, and holomorphy on
`𝔞*_ℂ` for the model `𝓘(ℂ, 𝔞*_ℂ)`, do not depend on the basis; the type is a synonym so
that this normed structure does not clash with the operator norm on linear maps.
`ComplexDual.ofReal α` is a real form `α` viewed in `𝔞*_ℂ`.

## Cones and root hyperplanes

- `positiveConeTranslate c = {ν ∈ 𝔞*_ℂ | Re ν(H_α) > c for every positive root α}`, with
  `H_α` the trace dual of `α`. For `c = 0` it is the open cone
  `{ν | ⟨Re ν, α⟩ > 0 for α > 0}` of Knapp's convergence criterion (Proposition 7.8,
  printed p. 181). For `c ≠ 0` it differs from Knapp's translate `⟨Re ν, α⟩ > c` by a
  positive rescaling of `α` in each simple factor (see above), so each family of
  translates is cofinal in the other.
- `IsRootHyperplane S`: `S = {ν | ν(H) = c}` for a root `α`, its trace dual `H` and some
  `c ∈ ℂ`, i.e. an affine hyperplane `⟨ν, α^∨⟩ = c'` orthogonal to a root.
- `IsLocallyFiniteRootHyperplaneFamily 𝓗`: every member of the set `𝓗` of subsets of
  `𝔞*_ℂ` is a root hyperplane, and the family is locally finite (Mathlib's
  `LocallyFinite`).
