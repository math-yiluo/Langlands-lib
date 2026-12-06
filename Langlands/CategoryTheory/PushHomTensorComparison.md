# Tensor comparisons and the mates of restriction exchanges

This module transfers a tensor compatibility from right adjoints to left
adjoints along mates. The motivating case is restriction and extension of
scalars, where restriction is the side on which exchange isomorphisms are
easy to describe.

## Results

Section `Doctrinal`. Let `adj : F ⊣ G` be an adjunction between monoidal
categories, with `F` oplax monoidal and `G` lax monoidal.

* `unit_comp_map_tensorHom_μ hμ f g`: assume `hμ`, that the tensorator of `G` is
  the transpose of the cotensorator of `F` followed by the counits,
  `μ_G(X, Y) = adj.homEquiv (δ_F(G X, G Y) ≫ (ε_X ⊗ ε_Y))`. This holds for
  `Adjunction.rightAdjointLaxMonoidal` and for every monoidal adjunction
  (`Adjunction.IsMonoidal`). Then for `f : F A ⟶ X` and `g : F B ⟶ Y`,
  `((η_A ≫ G f) ⊗ (η_B ≫ G g)) ≫ μ_G(X, Y) = η_{A ⊗ B} ≫ G(δ_F(A, B) ≫ (f ⊗ g))`.
  In words, the tensor product of the transposes of `f` and `g`, followed by
  `μ_G`, is the transpose of `δ_F ≫ (f ⊗ g)`.

Section `Transfer`. Let `adjT : TT ⊣ RT` (between `𝒯` and `𝒯'`) and
`adjS : TS ⊣ RS` (between `𝒮` and `𝒮'`) be adjunctions with oplax monoidal
left adjoints and lax monoidal right adjoints. Each satisfies the hypothesis
`hμ` above (hypotheses `hμT`, `hμS`). Let `Φ, Λ : 𝒯 ⥤ 𝒮` and
`Φ', Λ' : 𝒯' ⥤ 𝒮'` be functors, with exchange isomorphisms
`ρ : Φ' ⋙ RS ≅ RT ⋙ Φ` and `ρI : Λ' ⋙ RS ≅ RT ⋙ Λ`. Write
`ex = Adjunction.pushHomOfComapIso adjT adjS ρ : Φ ⋙ TS ⟶ TT ⋙ Φ'`
(module `WeilConjectures.CategoryTheory.ModuleObjects.ChangeOfScalarsSquare`),
the mate of `ρ.inv`, and `exI` likewise for `ρI`. Let
`d K W : Φ K ⊗ Λ W ⟶ Φ (K ⊗ W)` and `d' X Y : Φ' X ⊗ Λ' Y ⟶ Φ' (X ⊗ Y)` be
families of morphisms, with `d` natural in both variables (hypothesis `hd`).

* `pushHomOfComapIso_tensor_comparison`: assume `hB`, that the restriction
  exchanges are compatible with `d`, `d'` and the tensorators of the right
  adjoints:
  `μ_RS(Φ' X, Λ' Y) ≫ RS(d' X Y) ≫ ρ(X ⊗ Y) = (ρ X ⊗ ρI Y) ≫ d (RT X) (RT Y) ≫ Φ(μ_RT(X, Y))`.
  Then for all `K`, `W` in `𝒯`, the mates are compatible with `d`, `d'` and the
  cotensorators of the left adjoints:
  `TS(d K W) ≫ ex(K ⊗ W) ≫ Φ'(δ_TT(K, W)) = δ_TS(Φ K, Λ W) ≫ (ex K ⊗ exI W) ≫ d' (TT K) (TT W)`.
  The components of `ex` are morphisms `TS(Φ K) ⟶ Φ'(TT K)`.

## Proof

`unit_comp_map_tensorHom_μ` rewrites `μ_G` by `hμ` and uses naturality of the
unit and of `δ_F`.

For the transfer, both sides are compared through their transposes under
`adjS`. The transpose of a component of `ex` is `Φ(η_K) ≫ ρ⁻¹(TT K)`
(Mathlib's `unit_mateEquiv_symm`). The transpose of the left side is computed
by naturality of the unit of `adjS`, naturality of `d` in both variables and
the inverse of `hB` at `(TT K, TT W)`. Then `unit_comp_map_tensorHom_μ` for
`adjT` identifies `(η_K ⊗ η_W) ≫ μ_RT` with `η_{K ⊗ W} ≫ RT(δ_TT(K, W))`. The
same lemma for `adjS` identifies the result with the transpose of the right
side.

## Provenance

Internal. These are formal properties of mates of natural isomorphisms along
adjunctions (doctrinal adjunction, G. M. Kelly, *Doctrinal adjunction*, Lecture
Notes in Math. 420 (1974)). The module uses them for the compatibility of the
specialization cone with extension of scalars, internal work toward the
coefficient-ring tensor compatibility `IsVanishingBaseLineTwistCoefficient`
(module `Langlands.Correspondence.Laumon.LocalFourierBaseChange`). SGA 7 II,
Exposé XIII (2.1.2.4), p. 100, is the source of the specialization triangle,
whose third vertex is the complex of vanishing cycles. G. Laumon,
*Transformation de Fourier, constantes d'équations fonctionnelles et conjecture
de Weil*, Publ. Math. IHÉS 65 (1987), (2.5.2), p. 165, compares the three local
Fourier transforms with extension of the finite base field; it is the
base-change context of the statement served here, not a source of these
identities.
