# Invariant bilinear forms, fixed vectors and the augmentation submodule

The module `Langlands.LinearAlgebra.InvariantFormAugmentation` (namespace
`Langlands.LinearAlgebra`) proves an elementary orthogonality fact for a linear group action
and an invariant bilinear form. With the rank–nullity theorem it bounds the dimension of the
intersection of the fixed vectors with the augmentation submodule. It is the linear algebra
that turns Grothendieck's orthogonality theorem (SGA 7 I, Exposé IX, Théorème 2.4 and its
form (2.5.2), `U^t = V ∩ V^⊥`) into a rank inequality: under an inertia-invariant pairing the
vectors `σ x - x` are orthogonal to the fixed vectors, so the fixed vectors in the
augmentation submodule lie in `V ∩ V^⊥`. The module itself contains no geometry and has no
other literature source.

## Setting

`K` is a field, `M` a `K`-module, `G` a group and `ρ : G →* (M ≃ₗ[K] M)` a linear action.
`β : M →ₗ[K] M →ₗ[K] K` is a bilinear form, invariant in the sense
`β (ρ g x) (ρ g y) = β x y` for all `g`, `x`, `y`. No symmetry, alternation or
nondegeneracy of `β` is assumed.

## Definitions

- `actionFixedSubmodule ρ` is `⨅ g, LinearMap.ker ((ρ g).toLinearMap - 1)`, the vectors
  fixed by every `ρ g`. Written `V` below.
- `actionAugmentationSubmodule ρ` is `⨆ g, LinearMap.range ((ρ g).toLinearMap - 1)`, the
  submodule spanned by the vectors `ρ g x - x`. Written `I` below.

Both are `abbrev`s, written literally in the form `⨅ g, ker (ρ g - 1)` and
`⨆ g, range (ρ g - 1)`, so they unfold to these expressions wherever these appear.

## Results

- `invariantForm_augmentation_fixed_eq_zero`: if `z ∈ I` and `y ∈ V`, then
  `β z y = 0`. Proof: by induction on the supremum (`Submodule.iSup_induction`) it suffices
  to treat `z = ρ g x - x`. Since `ρ g y = y`,
  `β (ρ g x - x) y = β (ρ g x) (ρ g y) - β x y = 0` by invariance. The zero and sum cases are
  linear.
- `finrank_fixed_inf_augmentation_add_finrank_range_le`: if `M` is finite-dimensional, then
  `finrank (V ⊓ I) + finrank (range βV) ≤ finrank V`, where
  `βV = β.compl₁₂ V.subtype V.subtype : V →ₗ[K] V →ₗ[K] K` is the restriction of `β` to `V`.
  So `finrank (range βV)` is the rank of `β` on `V`. Proof: by the first result, the
  inclusion `V ⊓ I → V` lands in `ker βV`, and it is injective. Hence
  `finrank (V ⊓ I) ≤ finrank (ker βV)`. Rank–nullity
  (`LinearMap.finrank_range_add_finrank_ker`) gives
  `finrank (range βV) + finrank (ker βV) = finrank V`.
- `finrank_fixed_inf_augmentation_add_finrank_le_of_surjective`: let `M` be
  finite-dimensional and `π : V →ₗ[K] E` surjective. Suppose `π v = 0` for every `v ∈ V`
  with `β v w = 0` for all `w ∈ V`, so `π` kills the left kernel of `β` on `V`. Then
  `finrank (V ⊓ I) + finrank E ≤ finrank V`. Proof: as before, the inclusion `V ⊓ I → V`
  lands injectively in `ker π`. Rank–nullity for `π`, whose range is all of `E`, gives
  `finrank E + finrank (ker π) = finrank V`.

In the geometric application (the statement
`Langlands.AbelianScheme.StrictHenselianOrthogonalityRankStatement`), `M` is the rational
`ℓ`-adic Tate module of an abelian variety over the fraction field of a strictly Henselian
discrete valuation ring and `G` the monodromy group. There `β` would be an inertia-invariant
form such as the polarization form (2.5.1), and `E` the rational Tate module of the abelian
quotient of the identity component of the special fibre of the Néron model, of dimension `2a`.
A surjection `π` from `V` onto `E` that kills the left kernel `V ∩ V^⊥` of `β` on `V` amounts
to the inclusion `V ∩ V^⊥ ⊂ U^t`, which is part b) of Théorème 2.4, because `V / U^t` has rank
`2a`. The last result then gives `2a + dim (V ⊓ I) ≤ dim V`. This module constructs neither
`β` nor `π`.
