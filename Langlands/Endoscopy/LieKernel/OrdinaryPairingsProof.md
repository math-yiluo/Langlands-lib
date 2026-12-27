# Proof of the transport of invariant pairings through ordinary endoscopic data

The module proves `Langlands.Endoscopy.LieKernel.OrdinaryPairingsStatement` as the theorem
`Langlands.Endoscopy.LieKernel.ordinaryPairings`.

## The statement

Let `F` be a nonarchimedean local field of characteristic zero with algebraic closure `K`, and let
`G`, `S`, `H` be connected reductive affine group schemes of finite type over `F`. Let
`C : OrdinaryContext K G S H` be an ordinary endoscopic context: `S` is the quasi-split inner form
of `G`, `H` is the endoscopic group, and `C` records Galois-stable pinnings of `S` and `H` over `K`,
the isomorphism `C.ell` between the cocharacter lattices of their pinned tori, and the inner twist
from `G` to `S`. Assume `C.CarriesRoots`: for every root index `i` of `H` there is a root index `j`
of `S` with `ell(α_i^∨) = β_j^∨` and `⟨α_i, y⟩ = ⟨β_j, ell(y)⟩` for every cocharacter `y`.

A `Pairing M` is a symmetric nondegenerate bilinear form on the rational Lie algebra `Lie(M)(F)`
invariant under the adjoint action of `M(F)`. The statement asserts that

1. `G` has a pairing, and
2. for every pairing `B` on `G` there are pairings `D` on `S` and `E` on `H` such that every inner
   identification `C.InnerAt X Z a h` of the tori of regular charts of `G` and `S` induces an
   isometry of the centralizers from `B` to `D`, and every admissible image `Y : C.ImageAt y z`
   induces an isometry of the centralizers from `E` to `D`.

## Auxiliary declarations

- `ordinaryPairings_baseChangeAffine`, `ordinaryPairings_baseChangeFiniteType`: the base change
  `M_K` of an affine group scheme `M` (resp. one locally of finite type) is affine (resp. locally
  of finite type). They are used as local instances.
- `compl₁₂_isSymm_nondegenerate D e hs hD`: the pullback `D(e ·, e ·)` of a symmetric
  nondegenerate form along a linear equivalence `e` is symmetric and nondegenerate.
- `nondegenerate_of_apply D hD D' e he he0 h`: if `D'(a, b) = D(e a, e b)` for all `a`, `b`, where
  `D` is nondegenerate and `e` is a bijection with `e a = 0 → a = 0`, then `D'` is nondegenerate.
- `toralForm_nondegenerate_of_adjoint p hDs hD hinv`: over a field of characteristic zero, the
  restriction `toralForm p D` to the pinned torus of a split pinning `p` of a symmetric
  nondegenerate `Ad(M(k))`-invariant form `D` on `Lie(M)(k)` is nondegenerate.
- `compl₁₂_targetEquiv_adjoint f A D hD g x y`: for an isomorphism `f : N ≅ M` of group schemes, an
  `M(A)`-invariant form `D` on `Lie(M)(A)` pulled back along the induced isomorphism
  `Lie(N)(A) ≃ Lie(M)(A)` is `N(A)`-invariant.
- `OrdinaryContext.nonempty_pairing C`: for fields `F`, `K` of characteristic zero, `G` has a
  pairing.

## Proofs

`compl₁₂_isSymm_nondegenerate` and `nondegenerate_of_apply`: symmetry is inherited directly. For
nondegeneracy, if `a` is orthogonal to everything for `D'`, then `e a` is orthogonal to every
`e b`, hence to everything since `e` is surjective, so `e a = 0` and `a = 0`; the same on the right.

`toralForm_nondegenerate_of_adjoint` combines `lie_invariant_of_adjoint` (an `Ad`-invariant form
is invariant under the bracket, over the infinite field `k`) with `toralForm_nondegenerate`
(module `Langlands.GroupScheme.Reductive.ToralRestrictionForm`).

`compl₁₂_targetEquiv_adjoint`: the differential of `f` intertwines `adjoint N A g` with
`adjoint M A (g ≫ f)` (`lieKernelHomLinear_adjoint`), so invariance of `D` under `g ≫ f` gives the
claim.

To prove `OrdinaryContext.nonempty_pairing`, use the split pinning `C.pinS` to obtain a symmetric
nondegenerate `Ad(S_K(K))`-invariant form `B_S` on `Lie(S_K)(K)`
(`InvariantFormExistence.exists_invariantForm`). The algebraic inner twist `C.algebraic` gives
an isomorphism `φ : G_K ≅ S_K`. Pulling `B_S` back along its differential gives a symmetric
nondegenerate `Ad(G_K(K))`-invariant form on `Lie(G_K)(K)` (`compl₁₂_isSymm_nondegenerate`,
`compl₁₂_targetEquiv_adjoint`).

In a basis of `Lie(G)(F)`, symmetry and invariance under `G(F)` impose linear equations over `F`
on the entries of a Gram matrix. The pullback gives a solution over `K` with nonzero determinant.
Since `F` is infinite, rational specialization gives a solution over `F` with nonzero determinant,
hence a pairing on `G`. Here `exists_pairing_of_baseChange` in
`Langlands.Endoscopy.LieKernel.InvariantPairingBaseChange` is applied with `I := Empty`, so
no values are prescribed. The scalar extension of the resulting pairing need not equal the
pullback over `K`.

`ordinaryPairings`: part 1 is `OrdinaryContext.nonempty_pairing`. For part 2, let `B` be a pairing
on `G`.

- The pairing `D` on `S` and the inner clause come from `OrdinaryContext.exists_pairing_inner`
  (module `Langlands.Endoscopy.LieKernel.OrdinaryInnerPairing`). The `Ad(S(F))`-invariance of
  `D` is restated for the adjoint action of the points `AffinePoints S F` through the
  identification `AffineWeil.sectionsCoeffEquiv F S`.
- Let `B_K = formExtension D.form K` be the scalar extension of `D` to `Lie(S)(K)` and
  `κ_S : Lie(S_K)(K) ≃ Lie(S)(K)` the base change identification. The form
  `D_S(a, b) = B_K(κ_S a, κ_S b)` on `Lie(S_K)(K)` is symmetric (`formExtension_isSymm`),
  nondegenerate (`formExtension_nondegenerate_iff` and `nondegenerate_of_apply`) and
  `Ad(S_K(K))`-invariant (`formExtension_adjoint`, which uses that `S` is connected reductive, and
  `form_baseChange_adjoint`).
- Its restriction `q_S = toralForm C.pinS.toSplitPinning D_S` to the pinned torus of `S_K` is
  symmetric (`toralForm_isSymm`), nondegenerate (`toralForm_nondegenerate_of_adjoint`) and
  invariant under the Weyl group of `S` (`toralForm_weyl`). Its transfer
  `Q = transferForm … C.ell q_S` to the character side of the pinned torus of `H_K`, along the
  transpose of `C.ell`, is symmetric and nondegenerate (`transferForm_isSymm`,
  `transferForm_nondegenerate`), and Weyl invariant for `H` by `transferForm_weyl` (module
  `Langlands.LinearAlgebra.RootDatumTranspose`). This is where `C.CarriesRoots` is used.
- `Q` extends to a symmetric nondegenerate `Ad(H_K(K))`-invariant form `D_H` on `Lie(H_K)(K)`
  whose values on toral vectors of the pinned torus are the values of `Q` on their coordinates
  (`InvariantFormExtension.exists_invariantForm`).
- For every admissible image `Y` (tori `T_H → H`, `T → S` and admissible `a : T_H ≅ T`) and
  rational tangent vectors `t`, `t'` of `T_H`, the value of `D_H` on the images of `t ⊗ 1`,
  `t' ⊗ 1` is the image in `K` of `D(da(t), da(t')) ∈ F`, with `da(t)` viewed in `Lie(S)(F)`
  (`OrdinaryContext.ImageAt.form_eq`, module
  `Langlands.Endoscopy.LieKernel.OrdinaryImageIsometry`). If there is a rational admissible image,
  choose one and prescribe these values on its torus to obtain a pairing on `H` over `F`. The
  scalar extension of that pairing is adjoint-invariant and agrees with `D_H` on the chosen
  torus, so the two forms coincide over `K`: conjugation gives equality on the pinned torus,
  and the toral part determines the invariant form. This yields `E(t, t') = D(da(t), da(t'))`
  on every rational admissible image by comparing their values over `K`. If there is no rational
  admissible image, produce an invariant pairing with no prescribed values. These two cases
  are `OrdinaryContext.exists_pairing_of_image_values`.
- For the image clause, the centralizer of `y` in `Lie(H)(F)` is identified with `Lie(T_H)(F)`
  and the centralizer of `z` in `Lie(S)(F)` with `Lie(T)(F)` (`RegularChart.cartanEquiv`, module
  `Langlands.Endoscopy.LieTrace.CartanChart`). The map `e` is the composite of the first
  identification, the differential of `a`, and the second; it is induced by `a` (as in
  `RegularChart.exists_induces`). For centralizer vectors `v`, `w` with preimages `t`, `t'` in
  `Lie(T_H)(F)`, the values `D(e v, e w)` and `E(v, w)` are `D(da(t), da(t'))` and `E(t, t')`,
  which agree by the choice of `E`.

The elaboration of `ordinaryPairings` needs a raised heartbeat limit (`maxHeartbeats 1000000`): the
Lie algebras of base changes carry module structures from several instance paths, and unifying them
is expensive.
