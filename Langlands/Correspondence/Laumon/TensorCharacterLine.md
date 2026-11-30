# Tensoring with a character line, and transport of slope summands

This module compares, for an `E`-representation `A` of a group `H` (`E = PadicAlgCl ℓ`) and a
representation `L` isomorphic to the line `ladicCharacterLine χ` of a character
`χ : H →* Eˣ` (module `Langlands.Correspondence.Laumon.SlopeCalculus`), the tensor product
`A ⊗ L` with the twist `FiniteRepresentation.twist χ A`, which is `A` on the same carrier with
`h` acting by `χ(h) · A(h)`. It provides the transport lemmas through which a statement about
`V ⊗ L` phrased with the twist (as `SwanOneTensorStatement` is) can be read on `A ⊗ L` (as the
invariants `slopeOneTwistedSubspace` and `slopeOneTwistedSwan` of
`Langlands.Correspondence.Laumon.FourierRanks` are). The page of `SlopeCalculus` explains that
the Library represents Laumon's `V ⊗ L`, for a line `L` (Laumon 1987, Proposition (2.1.2.7),
pp. 153–154), by the twist; this module proves that the twist is isomorphic to the tensor
product with any representation isomorphic to the line, compatibly with slope summands and
fixed vectors. The content is elementary linear algebra and is not taken from a source.

## Transport along equivalences

* `fixedVectors_map_equiv`: an equivalence `e : ρ ≃ σ` of representations of `G` maps the vectors
  of `ρ` fixed by a subgroup `S` onto the vectors of `σ` fixed by `S`. One inclusion is
  `Langlands.FiniteImageSplitting.map_fixedVectors_le` for `e`, the other is the same lemma for
  `e⁻¹`.
* `slopeSummand_map_intertwining_le`: an intertwiner `A → B` maps each slope summand
  `slopeSummand f A μ` into `slopeSummand f B μ`. The Library lemma `slopeSummand_map_le`
  (module `Langlands.Correspondence.Laumon.SlopesProof`) states this when `A` and `B` have
  carriers in the same universe; here the
  two carriers may live in different universes, as is the case for `A ⊗ L` and the twist of
  `A` when `A` and `L` have carriers in different universes. The proof is the same: unfold
  `slopeSummand` (the vectors fixed by wild inertia for `μ = 0`; for `μ > 0` the vectors fixed
  by `G^{μ+}` that lie in the span of the `g v - v` with `g ∈ G^μ`; zero for `μ < 0`, the groups
  acting through `f`) and use that intertwiners preserve fixed vectors
  (`Langlands.FiniteImageSplitting.map_fixedVectors_le`) and these spans
  (`Langlands.FiniteImageSplitting.map_coinvariantsKer_le`).
* `slopeSummand_map_of_equiv`: an equivalence of representations maps each slope summand onto
  the slope summand of the same slope (both inclusions from the previous lemma).

## The isomorphism `A ⊗ L ≅ A ⊗ χ`

* `characterLineValue χ` and `twistCarrierEquiv χ A` are identity maps that record that the
  carrier of `ladicCharacterLine χ` is `E` and that the twist keeps the carrier of `A`; they are
  needed because these carriers are not syntactically `E` and `A`.
* `tprodCharacterLineEquiv A L χ e`, for `e : L ≅ ladicCharacterLine χ`, is the equivalence of
  representations `A ⊗ L ≅ FiniteRepresentation.twist χ A`, `v ⊗ l ↦ e(l) · v`
  (`tprodCharacterLineEquiv_tmul`). It is `id ⊗ e`, followed by `A ⊗ E ≅ A`; it intertwines
  because `e(L(h) l) = χ(h) e(l)`, so `h` acts on `e(l) · v` through `χ(h) · A(h)`.
* `map_range_tprodCharacterLineEquiv`: for a subspace `W` of `A`, the image of
  `W ⊗ L → A ⊗ L` (the subspace written `W ⊗ L`) is carried onto `W`, viewed in the twist.
  Elements `w ⊗ l` go to `e(l) · w ∈ W`; conversely `w` is the image of `w ⊗ e⁻¹(1)`.
* `map_twistCarrierEquiv`: a subspace of `A`, viewed in the twist, is itself.

## The two transported quantities

For a homomorphism `f : H →* Gal(Ω/K)` to the absolute Galois group of a nonarchimedean local
field and a subspace `W` of `A`:

* `finrank_slopeSummand_inf_range_tprod`: the slope-`μ` part of `W ⊗ L`,
  `slopeSummand f (A ⊗ L) μ ⊓ (W ⊗ L)`, has the dimension of
  `slopeSummand f (twist χ A) μ ⊓ W`. The equivalence `tprodCharacterLineEquiv` preserves
  dimensions and intersections, maps the slope summand onto the slope summand
  (`slopeSummand_map_of_equiv`) and `W ⊗ L` onto `W`.
* `range_tprod_inf_fixedVectors_eq_bot_iff`: for a subgroup `S` of `H`, `W ⊗ L` meets the
  `S`-fixed vectors of `A ⊗ L` trivially if and only if `W` meets the `S`-fixed vectors of the
  twist trivially, by the same equivalence and `fixedVectors_map_equiv`.

With `W = V_1` the slope-one summand of `A`, these identify Laumon's `s(V_1 ⊗ L)` and the
condition `(V_1 ⊗ L)^{G^{1-ε}} = 0`, computed in `A ⊗ L`, with the quantities of
`SwanOneTensorStatement`, computed in the twist.

## Declarations used

The module imports `Langlands.Correspondence.Laumon.SlopeCalculus` and
`Langlands.Correspondence.Laumon.SlopesProof`. All results are proved; they depend only on
`propext`, `Classical.choice` and `Quot.sound`.
