# The rank inequality of the orthogonality theorem from its kernel form

`Langlands.AbelianScheme.StrictHenselianOrthogonalityRankReductionStatement` is the
implication

`ChevalleyQuotientTateSurjectiveStatement → StrictHenselianOrthogonalityKernelStatement →
  StrictHenselianOrthogonalityRankStatement`

at a single universe `u`. Its hypotheses are the surjectivity of the `ℓ`-adic Tate module map
of a Chevalley quotient over an algebraically closed field and the kernel form of
Grothendieck's orthogonality theorem over a strictly Henselian discrete valuation ring. Its
conclusion is the rank inequality `2 a + dim (V ∩ I) ≤ dim V`. The module proves the
implication as `strictHenselianOrthogonalityRankReduction`.

## Proof

Fix the data of `StrictHenselianOrthogonalityRankStatement`: `W`, `L`, `A`, `N`, `ℓ` with
`hℓ : IsUnit (ℓ : W)`, the identity component `i : J ⟶ N.geometricSpecialFibre`, an abelian
scheme `B` of relative dimension `a` over `k = AlgebraicClosure (ResidueField W)`, a
Chevalley quotient `q : J ⟶ B.toCommGroupScheme` (smooth and surjective, with smooth, affine
and connected kernel), and the geometric point `s : Spec Ω ⟶ Spec L`. Write `V` for the
fixed subspace `Tate.PrimeAdic.rationalFixed s (geometricFiberFinite s) torsionFiniteEtale A
ℓ hu` and `I` for the augmentation submodule `⨆ g, LinearMap.range (ρ g - 1)`.

1. *Invertibility of `ℓ`.* The image of `ℓ` under `W → ResidueField W → k` is a unit, so
   `(ℓ : k) ≠ 0`, and `ℓ` is a unit in `Γ(Spec k, ⊤)` through `Scheme.ΓSpecIso`. From `hu 1`,
   `ℓ` is a unit in `Γ(Spec L, ⊤)`.
2. *Dimensions.* `exists_hasRelativeDimension_of_field` gives a relative dimension `g` of
   `A`, and `Tate.PrimeAdic.geometricPrimeAdicRank` at `s` shows that the rational Tate
   module of `A` at `s` is finite dimensional; hence so is its subspace `V`. The same theorem
   at the identity of `Spec k` gives `Module.finrank ℚ_ℓ V_ℓ(B) = 2 a`.
3. *The surjection.* Let `π : V → V_ℓ(B)` be `N.inertiaInvariantTateEquiv s ℓ hℓ hu i hi`
   followed by `GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ
   (CommGroupScheme.groupHom q)`. The first map is a linear equivalence. The second is by
   definition the base change `ℚ_ℓ ⊗_{ℤ_ℓ} -` of the integral map
   `GroupScheme.Tate.PrimeAdic.map`, which is surjective by
   `ChevalleyQuotientTateSurjectiveStatement` (step 1 supplies `(ℓ : k) ≠ 0`). Base change
   preserves surjectivity (`LinearMap.baseChange_eq_lTensor`, `LinearMap.lTensor_surjective`),
   so `π` is surjective.
4. *Vanishing.* `StrictHenselianOrthogonalityKernelStatement` gives `N.OrthogonalityKernel`;
   applied to `ℓ`, `i`, `q` and `s`, this predicate says exactly that `π v = 0` for every
   `v ∈ V` with `v ∈ I`.
5. *Rank-nullity.* `LinearAlgebra.finrank_inf_add_finrank_le_of_vanishing` (in
   `Langlands/LinearAlgebra/AugmentationSubmoduleRank.lean`) turns a surjection from `V`
   that vanishes on `V ∩ I` into `dim (V ∩ I) + dim V_ℓ(B) ≤ dim V`. With
   `dim V_ℓ(B) = 2 a` this is the conclusion.

## Source

The argument is the rank count of the diagram of inclusions (2.5.4) in SGA 7 I, Exposé IX
(Grothendieck, *Modèles de Néron et monodromie*, registered transcription
`grothendieck-1972-sga7-i-expose-ix-sections-2-4-transcription`), together with the prose that
follows the diagram. There, `V / W` has rank `2 α`, with `W = V ∩ V^⊥` the toric part. The
prose derives this rank from the second relation (2.1.11), `rang T_ℓ(A_o^o / T_o) = 2 α`,
together with the exact sequence (2.1.6). (The displayed formula (2.5.5) of the transcription
reads `rang V / V ∩ V^⊥ = rang V / W = 2 λ`. This conflicts with the diagram (2.5.4) and the
prose for the same quotient, which give `2 α`. The count here uses `2 α`.) Here the toric part
is replaced by the kernel of `π`, and the orthogonality theorem enters only through the
inclusion of `V ∩ I` in that kernel.
