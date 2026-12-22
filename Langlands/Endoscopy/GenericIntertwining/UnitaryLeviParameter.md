# The tempered L-parameter of a representation of a standard Levi subgroup of a unitary group

## Source

- C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*,
  arXiv:1206.0882v5, §3.3, pp. 50–51: a proper Levi subgroup of `G = U_{E/F}(N)` decomposes as
  `M ≅ G_{E/F}(N'_1) × ⋯ × G_{E/F}(N'_{r'}) × G_-` with `G_- ≅ U_{E/F}(N_-)` and
  `2N'_1 + ⋯ + 2N'_{r'} + N_- = N` (3.3.1)–(3.3.2), where `G_{E/F}(N') = Res_{E/F} GL(N')`. The
  normalizing factor `r_{P'|P}(φ_λ)` is computed from the parameter `φ` of `M` through
  `ρ^∨_{P'|P} ∘ φ_λ` (3.3.3).
- The same source, §2.2, pp. 11–13: an L-parameter of `U_{E/F}(N)` is determined by its
  restriction to `L_E`, an `N`-dimensional representation `ρ`; for `G_{E/F}(N)` the parameter
  is `σ ↦ (ρ(σ), ρ^c(σ)) ⋊ σ` on `L_E`, with `ρ^c(σ) = ρ(w_c⁻¹ σ w_c)` for `w_c ∈ W_F` outside
  `W_E` (2.2.2)–(2.2.3); parameters of unitary groups are conjugate self-dual,
  `ρ^c ≅ ρ^∨` (Lemma 2.2.1).
- J. Arthur, *The endoscopic classification of representations: orthogonal and
  symplectic groups*, AMS Colloquium Publications 61 (2013), §2.3, p. 80 (PDF p. 96),
  (2.3.4)–(2.3.5), and p. 83 (PDF p. 99), Proposition 2.3.1: the same decomposition for
  orthogonal and symplectic groups, of which this is the unitary counterpart. In the standard
  representation of the dual group the weight spaces of a general linear block carry the
  parameter of the block and its dual (for unitary groups, its conjugate dual), and the zero
  weight space carries the parameter `φ_-` of `G_-`.

## Definitions

Let `F` be a p-adic field and `E` a p-adic field with `[Algebra F E]`,
`[Algebra.IsQuadraticExtension F E]` and `[IsScalarTower ℚ_p F E]`. Let
`QuasiSplitUnitary.points F E b n` be the quasi-split unitary group of `E/F` in
`N = SplitBC.size b n` variables (`N = 2n` for `b = .sp`, `N = 2n + 1` for `b = .oddSO`) in the
Library's matrix model, and `c` cuts of `n`. Its standard parabolic subgroup
`standardParabolic F E b c` has Levi subgroup `M = ∏_{k ∈ c.ends} GL_{width k}(E) × U_{N_-}`,
`N_- = SplitBC.size b (n - c.last)`, and the block `k` occupies the coordinates
`c.start k ≤ i < k` of the matrix (`standardLeviEquiv`).

- `unitaryIndex q m : Classification.Index (Quadratic W)` is `Index.unitary q m`, the index of
  the packet systems for the unitary group `U_m` of the quadratic extension cut out by the
  quadratic character `q`. Its standard degree is `m`, and its Weil group `Index.Weil` is the
  kernel of `q`.
- `intermediateAlgebra F E'`, a module-local instance: the `ℚ_p`-algebra structure of an
  intermediate field `E'` of the specified algebraic closure of `F` that the p-adic field
  `E'.asPadicField` carries (through `F`). It fixes the `ℚ_p`-structure in the type of `κ`
  below; a module that applies the definitions to its own `κ` enables it with
  `attribute [local instance]`.
- `intermediateWeilOf F E E' κ : localWeilGroup E ≃ₜ* weilSubgroup F E'`, for an
  intermediate field `E'` (`LocalFactor.CommonClosure.Extension F`) and a `ℚ_p`-algebra
  isomorphism `κ : E' ≃ E`: the local Weil map of `κ` (`Weil.Local.extensionWeilEquiv`)
  followed by the identification of the Weil group of `E'.asPadicField` with the fixing
  subgroup `W_{E'}` of `W_F` (`standaloneWeilEquiv`). The local Weil map uses a chosen
  extension of `κ` to the algebraic closures; another choice changes the map by an inner
  automorphism, which does not change L-classes.
- `IsTemperedLeviParameter F E E' κ b c cGL q L ψ e X π τ σ : Prop`, for
  - `E'`, `κ` as above, the Levi datum `b`, `c`;
  - a map `cGL : Correspondence.FullMap E` (a candidate local Langlands correspondence for
    the general linear groups over `E`);
  - a quadratic character `q` of `W_F`, a local packet system
    `L : Classification.LocalSystem (localWeilGroup F)` and a parameter `ψ` of the index
    `G_- = unitaryIndex q N_-`;
  - a continuous isomorphism `e` from the group of the packet table of `G_-` at the key of `ψ`
    onto `points F E b (n - c.last)`;
  - `X : Weight N → Σ d, LRep .nonarchimedean (weilSubgroup F E') d`, the weight spaces of the
    standard representation of the dual group `GL_N(ℂ)`, restricted to `W_{E'}`;
  - a representation `π` of `M`, representations `τ_k` of `GL_{width k}(E)` and `σ` of
    `points F E b (n - c.last)`.

  It holds when:
  1. `κ` is the identity on `F`: `κ (algebraMap F E' x) = algebraMap F E x`;
  2. `ker q = weilSubgroup F E'`, so `q` is the quadratic character of `E'/F`;
  3. `π` has the inducing model `(τ_k)_k, σ` (`QuasiSplitUnitary.IsInducingModel`);
  4. for each block `k ∈ c.ends` and each coordinate `i : Fin N` with `c.start k ≤ i < k`,
     there are `φ, φ'` of dimension `width k` with
     `X (restrict (Unitary.level b c) (axis i)) = ⟨width k, φ⟩`,
     `X (restrict (Unitary.level b c) (-axis i)) = ⟨width k, φ'⟩`, `φ` tempered (`TemperedL`),
     `φ'` equivalent (`lClassOf`) to the dual of `QuadraticWeilLift.conjugateL s φ`,
     `x ↦ φ (w⁻¹ x w)`, for every lift `s` with element `w ∈ W_F` outside `W_{E'}`, and `τ_k`
     attached to `φ` by `cGL` through `intermediateWeilOf F E E' κ` (`IsGLParameterOf`);
  5. `X 0 = ⟨N_-, φ₀⟩`, and `φ₀` read on `ker q` (through `CoTempered.ground`, which is the
     inclusion of `ker q` into `W_F`) is the restriction of a tempered Arthur representative of
     `ψ` (`RepresentsTemperedParameter`);
  6. `RepresentsOccurrence` for the table of `G_-` at the key of `ψ`, through `e`: `σ` maps
     nonzero and equivariantly into the model of an occurrence of the packet of `ψ`.

On the Galois-fixed split centre of the dual Levi subgroup (`Unitary.level b c`, with negative
reversal as Galois action) the weights `e_i` and `-e_{N-1-i}` have the same restriction, so the
weights `restrict (Unitary.level b c) (± axis i)` for the coordinates `i` of the blocks, together
with `0`, are all the restricted standard weights. The class of the conjugate in item 4 does not
depend on the lift `s`. Item 4 is not invariant under replacing `κ` by its composite with the
Galois conjugation of `E'/F`: that replaces `τ_k` by its Galois conjugate. Item 1 makes `κ` an
`F`-isomorphism; the predicate is stated for the given `κ`.

## Use

This predicate is the unitary counterpart of `SplitBC.IsTemperedLeviParameter` (module
`Langlands.Endoscopy.GenericIntertwining.ClassicalLeviParameter`). The weight spaces `X` are those
through which `ArthurNormalization.UnitaryBlockPairs h w hw r (Unitary.level b c) X pair`
computes Arthur's normalizing factors over `W_F`. The predicate places no condition on `cGL` or
`L`. A statement using it adds the hypotheses on the GL correspondence and the conditions on the
packet system that it needs.
