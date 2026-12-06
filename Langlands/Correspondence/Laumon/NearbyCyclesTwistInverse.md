# The inverse of the twist of nearby cycles

For a nearby-cycles model `M` (weil-conjectures `NearbyCyclesModel`, with
total space `M.total`, special fibre `i = M.i`, generic map `j = M.j` and
`ε = M.ε`), nearby cycles are `Ψ A = Li^* Rj_* Lε^* A`. For a dualizable
complex `W` on the total space and an isomorphism `e : Lε^* T ≅ Lj^* W`,
weil-conjectures constructs the twist of nearby cycles
`NearbyCyclesModel.nearbyCyclesTwistIso Λ hW e A : Ψ (A ⊗ T) ≅ Ψ A ⊗ Li^* W`
(module `WeilConjectures.TraceFormula.Specialization.NearbyCyclesTateTwist`).
This file computes its inverse.

* `Langlands.Henniart.Laumon.nearbyCyclesTwistIso_inv_eq`: the inverse
  `Ψ A ⊗ Li^* W ⟶ Ψ (A ⊗ T)` is the tensorator of `Li^*` at
  `(Rj_* Lε^* A, W)`, followed by `Li^*` of the composite of
  - the projection morphism
    `Rj_* Lε^* A ⊗ W ⟶ Rj_* (Lε^* A ⊗ Lj^* W)` of the derived adjunction
    `Lj^* ⊣ Rj_*` (`derivedUpperStarLowerStarAdjunction Λ M.j`),
  - `Rj_*` of `Lε^* A ◁ e⁻¹`, and
  - `Rj_*` of the tensorator `Lε^* A ⊗ Lε^* T ⟶ Lε^* (A ⊗ T)`.

The file also proves four general categorical statements:

* `CategoryTheory.Adjunction.map_whiskerLeft_unit_comp_tensor_eq`: for an
  adjunction `F ⊣ G` with `F` monoidal, lax monoidal functors `E`, `I` and an
  isomorphism `e : E T ≅ F W`, the composite
  `I(G(E A)) ◁ I(unit_W ≫ G e⁻¹) ≫ μ_I ≫ I(μ_G ≫ G μ_E)` is equal to
  `μ_I ≫ I(projection morphism ≫ G(E A ◁ e⁻¹) ≫ G μ_E)`. Here `μ_G` is the
  lax structure of the right adjoint, the transpose of `δ_F` followed by the
  tensor product of the counits.
* `CategoryTheory.Functor.map_eq_map_whiskerLeft_refl_inv_comp_map`: `G.map g`
  is unchanged by precomposing with `G.map (X ◁ (Iso.refl Y).inv)`.
* `CategoryTheory.eq_comp_of_eq_comp_of_eq`: from `x = y ≫ z` and `z = w`,
  `x = y ≫ w`.
* `CategoryTheory.Functor.comp_map_comp_map_eq_of_whiskerLeft_refl`: an
  equation `n = m ≫ I.map (p ≫ G.map (X ◁ (Iso.refl Y).inv) ≫ G.map g)` gives
  `m ≫ I.map (p ≫ G.map g) = n`.

The last three are small rewriting steps. They let the computation be applied
with `e = Iso.refl` to presentations of the same objects that agree only up
to unfolding of definitions.

The computation is the projection-formula calculation for the derived
adjunction `Lj^* ⊣ Rj_*`; it is an internal construction. SGA 7 XIII
(2.1.2.3)–(2.1.2.4), printed pp. 99–100, gives the nearby-cycles term and the
specialization triangle.

Use: in `Langlands.Correspondence.Laumon.VanishingBaseLineTwist`, the
inverse formula, applied with `e = Iso.refl` through
`traitNearbyCyclesTwistIso_refl_inv_eq`, proves `chartConeTensorHom_hom₂_eq`.
That lemma identifies the second component of the comparison
`chartConeTensorHom` of the cone triangles of specialization with tensor
products, transported to the nearby-cycles vertex, with the inverse of the
twist of nearby cycles `nearbyCyclesTwistIso` of the strict chart. This is
the second-vertex equation needed to compare the vanishing-cycles triangle
with its tensor product by `Li^* W`.

## Proof

In weil-conjectures, `nearbyCyclesTwistIso` is the inverse of
`Ψ A ◁ twistSpecializationMap e ≫ tensorMap A T : Ψ A ⊗ Li^* W ⟶ Ψ (A ⊗ T)`.
So its inverse is that map. Unfolded, the map is the left side of
`map_whiskerLeft_unit_comp_tensor_eq` for `F ⊣ G` the derived adjunction
`Lj^* ⊣ Rj_*`, `E = Lε^*` and `I = Li^*`, and the statement is that identity
applied as a term.

The abstract identity follows from the description of the projection
morphism as `G(E A) ◁ unit_W ≫ μ_G` (`Adjunction.whiskerLeft_unit_comp_homEquiv`)
and from the naturality of `μ_G` and `μ_I` in the right variable. The three
small statements are proved by `simp` and by rewriting.
