# The common kernels of the roots under `φ_*`

This module, `Langlands.Geometry.Building.Admissible.ApartmentEmbedding.RootAnnihilator`,
compares the subspaces `V(S)^Φ = rootAnnihilator B_G.i` and `V(S')^Φ = rootAnnihilator B_M.i`,
the common kernels of the relative roots, along `φ_* = cocharacterMapReal φ`. Declarations are
in the namespace `Langlands.Geometry.Building.ApartmentEmbedding`.

## Contents

| Lean name | Content |
| --- | --- |
| `isCentral_comp_of_isRepresentedBy hm he` | If `m : M ⟶ H` represents `Z_H(a ≫ e)` and `e_M ≫ m = e`, then `a ≫ e_M` is central in `M` |
| `cocharacterMapReal_comp_apply` | `(f ≫ g)_* = g_* ∘ f_*` |
| `cocharacterMapReal_mem_rootAnnihilator hG hM haG hcen hφ hv` | If `a_G : A ⟶ G` is the split component of `G`, `a_G ≫ e_M` is central in `M` and `IsChartTorusMap B_G B_M e_M 1 h φ`, then `φ_*` maps `V(S)^Φ` into `V(S')^Φ` |
| `mem_rootAnnihilator_of_cocharacterMapReal_mem hM hφ hv` | With `e_M` a monomorphism, `φ_* v ∈ V(S')^Φ` implies `v ∈ V(S)^Φ` |
| `eq_zero_of_forall_translationAction_eq R t ht` | Given reflection representatives `R : RelativeRootReflectionData i`, the only vector of `V(S)/V(S)^Φ` fixed by all of `N_G(S)(F)` is `0` |

## Proofs as implemented

- `isCentral_comp_of_isRepresentedBy`: a point `w` of `M` maps under `m` into the centralizer
  of `a ≫ e`. So `(x ≫ a ≫ e_M) · w` and `w · (x ≫ a ≫ e_M)` have the same image under `m`, and
  they are equal because `m` is a monomorphism.
- `cocharacterMapReal_mem_rootAnnihilator`: by `relativeSplitCentralDirections` (the published
  proof of the split central directions statement) there is `f : A ⟶ S` with `f ≫ B_G.i = a_G`
  whose real cocharacter map has range `V(S)^Φ`. So `v = f_* w`. Composing with `h`, the torus
  map `(f ≫ φ) ≫ B_M.i` equals `a_G ≫ e_M` up to the isomorphism `Ad(h)`, so it is central.
  Hence every root of `(M, S')` restricts to zero along `f ≫ φ`
  (`root_restrict_eq_zero_of_isCentral`), and `φ_* (f_* w) = (f ≫ φ)_* w` lies in `V(S')^Φ`.
- `mem_rootAnnihilator_of_cocharacterMapReal_mem`: a root `a` of `(G, S)` is a root of
  `S → M` through `e_M` (`roots_subset_comp`). By `IsChartTorusMap.comp_eq` and
  `mem_roots_comp_iff` it is the restriction `χ ∘ φ` of a root `χ` of `(M, S')`
  (`roots_comp_iso_hom` removes `Ad(h)`). Then `a(v) = χ(φ_* v) = 0`
  (`eval_cocharacterMapReal`).
- `eq_zero_of_forall_translationAction_eq`: for a root `a`, the representative
  `n = R.representative a` satisfies `n⁻¹ · a = -a`. If `[v]` is fixed by `n`, then
  `a(n · v - v) = 0`, so `-a(v) = a(v)` and `a(v) = 0`.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`, §14.4 (printed p.498):

- "Recall that `A(S, G)` is an affine space under the vector space `V(S/A_G)`. We have
  `(S ∩ A_M)⁰ = A_G`."
- An equivariant embedding is "an affine map whose derivative is the embedding
  `V(S/A_G) → V(T/A_M)`".

The first two lemmas give the map `V(S/A_G) → V(T/A_M)` induced by `φ_*` and show that it is
injective. The last lemma gives the uniqueness of the `N_G(S)(k)`-equivariant isomorphism of
affine spaces used in part (2) of the proof (printed p.499). There the uniqueness is stated as
"the unique `N_G(S)(k)`-equivariant isomorphism of affine spaces"; it holds because
`V(S/A_G)` has no nonzero `N_G(S)(k)`-fixed vectors.
