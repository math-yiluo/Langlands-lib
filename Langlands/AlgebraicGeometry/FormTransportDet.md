# Determinants of transported frames of relative one-forms

This module proves a chain rule for determinants along semilinear maps. It applies the rule to
the transport of relative one-forms (`formTransport`, module `RelativeFormTransport`), comparing
determinants of bases on charts with a global frame. It contains no `sorry` and no new axioms.

## Mathematical content

Let `σ : A → A'` be a ring homomorphism and `F : M → M'` a `σ`-semilinear map. Let `β` be a basis
of the `A`-module `M` and `ψ` a basis of the `A'`-module `M'`, both indexed by a finite type `κ`.
For every family `v : κ → M`,

`ψ.det (F ∘ v) = ψ.det (F ∘ β) · σ (β.det v)`.

In matrix terms, the matrix of `F ∘ v` in `ψ` is the product of the matrix of `F ∘ β` in `ψ`
with the image under `σ` of the matrix of `v` in `β`. In particular, if `F ∘ β = ψ`, then
`ψ.det (F ∘ v) = σ (β.det v)`.

**Frame identity.** Let `g, g' : X ⟶ Y` be morphisms over `b : T ⟶ S`, with structure maps
`fX : X ⟶ T` and `fY : Y ⟶ S`, and let `E` be a global frame of `Ω_{Y/S}`. Suppose that `g` and
`g'` transport each member of `E` to the same relative one-form on `X`. Let `β`, `β'` be bases of
`Ω_{Y/S}` on opens `N`, `N'` of `Y`, and let `ψ` be a basis of `Ω_{X/T}` on an open
`G ⊆ g⁻¹ N ∩ g'⁻¹ N'` that is the transport of `β'` along `g'`. Then

`g^*(β.det E|_N) · ψ.det (g^* β) = g'^*(β'.det E|_{N'})` in `Γ(X, G)`.

So the determinant of `g^* β` with respect to `g'^* β'` is the quotient of the pulled-back
frame determinants. For translations of an abelian variety, which preserve invariant
differential forms, this is the computation behind the comparison of determinant sections in
Bosch, Lütkebohmert and Raynaud, *Néron Models*, 1990, §4.3 (proofs of Lemma 1 and
Proposition 4).

## Declarations

Namespace `Langlands.Scheme`.

- `det_comp_semilinear F β ψ v`: `ψ.det (F ∘ v) = ψ.det (F ∘ β) * σ (β.det v)` for a
  `σ`-semilinear map `F`, bases `β` and `ψ`, and a family `v`.
- `det_comp_semilinear_of_eq F β ψ hψ v`: if `F (β i) = ψ i` for all `i`, then
  `ψ.det (F ∘ v) = σ (β.det v)`.
- `appLE_det_mul_det_formTransport b E g g' w w' hN hN' β β' ψ hψ hinv`: the frame identity.
  The hypothesis `hψ` says that `formTransport g' b w' hN' (β' i) = ψ i`, and `hinv` says that
  `g` and `g'` transport the members `globalSectionBasis E ⊤ k` of the frame to the same forms.
  The conclusion is
  `g.appLE N G hN (β.det (globalSectionBasis E N)) * ψ.det (fun i => formTransport g b w hN (β i)) = g'.appLE N' G hN' (β'.det (globalSectionBasis E N'))`.

## Proofs

`det_comp_semilinear`: by `Basis.det_apply`, `RingHom.map_det` and `Matrix.det_mul`, it suffices
to compare matrix entries. Expand `v k = Σ_j β.repr (v k) j • β j` (`Basis.sum_repr`) and use
semilinearity of `F` and linearity of `ψ.repr`. The entry `(i, k)` of the matrix of `F ∘ v` is
then `Σ_j ψ.repr (F (β j)) i · σ (β.repr (v k) j)`, which is the entry of the matrix product.
`det_comp_semilinear_of_eq` follows with `Basis.det_self`.

`appLE_det_mul_det_formTransport`: the members of `E` on `N` and on `N'` are restrictions of the
global members (`globalSectionBasis_restrict`). Transport of a restriction is transport of the
original form (`formTransport_of_restrict`). With `hinv`, this gives
`formTransport g … (E|_N k) = formTransport g' … (E|_{N'} k)` for every `k`. Applying
`det_comp_semilinear` to `formTransport g` and the family `E|_N` gives the left side up to
commutativity. Applying `det_comp_semilinear_of_eq` to `formTransport g'`, `β'` and `ψ` turns
the common determinant `ψ.det (g'^* E|_{N'})` into `g'^*(β'.det E|_{N'})`.
