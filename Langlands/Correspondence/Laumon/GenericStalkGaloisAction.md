# The Galois action on the stalk at a geometric point over a field point

The module `Langlands.Correspondence.Laumon.GenericStalkGaloisAction` compares two actions on
the stalk of an étale sheaf at a geometric point lying over a point `y : Spec K → X` with values
in a field:

1. the action of `Gal(Ω/K)` on the fibre of `y^* F` at the Galois point `Spec Ω → Spec K`, which
   defines the generic Galois module `torsionGenericMonodromy` when `y` is the generic point of a
   curve;
2. for a finite locally constant sheaf `F` of modules over a finite ring, the action of a
   fundamental group `G` of `X` on the stalk `F_s` at `s = Spec Ω → Spec K → X`, defined in
   weil-conjectures through the finite étale `X`-scheme representing `F`
   (`AlgebraicGeometry.Scheme.IsFiniteLocallyConstantSheaf.galoisAct`).

It shows that the action of `σ` in (1), and the action in (2) of the image of `σ` in `G` under
weil-conjectures' `AlgebraicGeometry.Scheme.FiniteEtale.galoisToFundamentalGroup`, are both the
map of stalks given by the automorphism `Spec σ` of `s`; so the identification of fibres
intertwines `σ` with its image in `G`. This precomposition formula describes the action of `G`
only after restriction along `galoisToFundamentalGroup`: it is a statement about the images of
Galois elements, not about arbitrary elements of `G`. With the equivariance result of
`Langlands.CategoryTheory.Galois.FiberEquivariance` the module also shows, for a connected scheme,
that a map of stalks commuting with a subgroup acting transitively on connected fibres commutes
with all of `G`.
This is how SGA 1, Exposé V, §7 (printed p. 115) and Propositions 6.9 and 8.2 (printed pp. 113
and 117) are used to compare a sheaf with its generic Galois module.

## Statements

### The fibre of `h^* F` at the Galois point (namespace `Langlands.Henniart.Laumon`)

Let `Λ` be a field in `Type (u + 1)`, `X` a scheme, `h : Spec L ⟶ X` a morphism from the spectrum
of a field, `Ω` a separably closed field with an `L`-algebra structure and `F` an étale sheaf of
`Λ`-modules on `X`. The point `galoisPoint L Ω` of weil-conjectures is the geometric point
`specAlgebraMap L Ω : Spec Ω → Spec L` of the small étale site of `Spec L`, lifted to the
universe `u + 1`, and `galoisPointAct L Ω` lets `σ` act on its fibre by precomposition with
`galoisOverHom σ` (that is `Spec σ`).

- `galoisFiberUpperStarModuleIso Λ Ω h F`: the isomorphism of `Λ`-modules between the fibre of
  `(Etale.upperStar _ h).obj F` at `galoisPoint L Ω` and the stalk of `F` at the geometric point
  `specAlgebraMap L Ω ≫ h`. It is the composite of weil-conjectures' `uliftSheafFiberIso`
  (removing the universe lift) and `Etale.upperStarCompSheafFiberIso` (the stalk of a pullback),
  so it is the `Λ`-linear form of the Library's `galoisFiberUpperStarIso`
  (`Langlands.Correspondence.Laumon.TorsionBoundaryConjugation`), which is the same isomorphism
  of abelian groups.
- `toPresheafFiber_galoisFiberUpperStarModuleIso_inv` and its form on elements
  `galoisFiberUpperStarModuleIso_inv_toPresheafFiber`: the inverse sends the germ of
  `t ∈ F(V)` at a point `v` of `V` over `Spec Ω → Spec L → X` to the germ of the image of `t`
  under the unit of `h^* ⊣ h_*` at the corresponding point of `V ×_X Spec L`
  (`pointSmallEtaleFiberEtaleIso`).
- `galoisFiberUpperStarModuleIso_inv_presheafFiber_galoisOverHom`: for `σ ∈ Gal(Ω/L)`, the
  inverse carries the map of stalks given by the morphism of points
  `pointSmallEtalePrecompHom (galoisOverHom σ).left` (precomposition with `Spec σ`) to the
  action of `σ` on the fibre of `h^* F` given by
  `Langlands.Sheaf.PointActionModules.fiberRepresentation (galoisPoint L Ω) (galoisPointAct L Ω)`.

### Finite locally constant sheaves (namespace `AlgebraicGeometry.Scheme`)

Let `Y` be a scheme, `s : Spec Ω ⟶ Y` a geometric point with `Ω` separably closed, `Λ` a finite
commutative ring in `Type (u + 1)` and `F` a sheaf of `Λ`-modules with
`hF : IsFiniteLocallyConstantSheaf F`. Write `P` for the finite étale `Y`-scheme representing the
underlying sheaf of sets of `F`, the image of `hF.toFLC` under the inverse of
`FiniteEtale.equivalenceFiniteLocallyConstant Y`.

- `IsFiniteLocallyConstantSheaf.fiberEquiv s hF`: the bijection between the stalk `F_s` and the
  geometric fibre of `P` at `s`, composed of weil-conjectures' `hF.stalkEquiv s`,
  `FiniteLocallyConstant.stalkEquiv s hF.toFLC` and the removal of a universe lift.
- `IsFiniteLocallyConstantSheaf.galoisAct_eq_fiberEquiv`: for a group `G` acting on the
  geometric fibres at `s`, `hF.galoisAct s G g x` is `fiberEquiv⁻¹ (g • fiberEquiv x)`. This is
  the definition of `galoisAct`, restated.
- `IsFiniteLocallyConstantSheaf.fiberEquiv_toPresheafFiber`: `fiberEquiv` sends the germ at `v`
  of `t ∈ F(V)` to the image of `v` under the morphism `V ⟶ P` that corresponds to `t` (through
  the counit of the equivalence).
- `IsFiniteLocallyConstantSheaf.fiberEquiv_presheafFiber_precomp`: for an endomorphism `a` of
  `Spec Ω` with `a ≫ s = s`, the image under `fiberEquiv` of the map of stalks given by
  `pointSmallEtalePrecompHom a` has underlying morphism `a ≫ (fiberEquiv p).left`: on the
  geometric fibre of `P` it is precomposition with `a`.
- `specMap_comp_pointOfAlgebra`: for `y : Spec K ⟶ Y` and `σ ∈ Gal(Ω/K)`,
  `Spec σ ≫ pointOfAlgebra Ω y = pointOfAlgebra Ω y`, where `pointOfAlgebra Ω y` is
  `Spec Ω → Spec K → Y`.
- `IsFiniteLocallyConstantSheaf.galoisAct_galoisToFundamentalGroup`: let `Y` be connected and `G`
  a fundamental group of the fibre functor at `s = pointOfAlgebra Ω y` in the sense of Mathlib's
  `CategoryTheory.PreGaloisCategory.IsFundamentalGroup`, with a compact topological group
  structure. Then the image `galoisToFundamentalGroup y (Iso.refl _) G σ` of `σ ∈ Gal(Ω/K)` acts
  on `F_s` by the map of stalks given by `pointSmallEtalePrecompHom (Spec σ)`.
- `IsFiniteLocallyConstantSheaf.galoisAct_comm_of_isPretransitive`: let `Y` be connected
  (`ConnectedSpace Y`), let `G` act naturally on the geometric fibres at `s` (`IsNaturalSMul`)
  and let `ρ : H →* G` be such that for every connected finite étale `Y`-scheme `P` the group `H`
  acts transitively through `ρ` on the fibre of `P` at `s`. Let `F`, `F'` be finite locally
  constant sheaves of `Λ`-modules and `φ : F_s → F'_s` any map with
  `φ (galoisAct (ρ k) x) = galoisAct (ρ k) (φ x)` for all `k ∈ H`. Then
  `φ (galoisAct g x) = galoisAct g (φ x)` for every `g ∈ G`. Connectedness of `Y` is a hypothesis
  of the lemma and is used by its proof: only on a connected scheme is the geometric fibre functor
  at `s` a fibre functor of the Galois category `Y.FiniteEtale`. The lemma makes no claim for
  schemes that are not connected.

### Combination (namespace `Langlands.Henniart.Laumon`)

- `galoisFiberUpperStarModuleIso_hom_fiberRepresentation`: let `Λ` be a finite field, `X` a
  connected scheme, `y : Spec K ⟶ X`, `Ω` a separably closed `K`-algebra, `G` a fundamental
  group at `pointOfAlgebra Ω y` as above and `F` a finite locally constant sheaf of
  `Λ`-modules. Then `galoisFiberUpperStarModuleIso Λ Ω y F` sends the action of `σ ∈ Gal(Ω/K)`
  on the fibre of `y^* F` at `galoisPoint K Ω` (by `fiberRepresentation`) to the action of
  `galoisToFundamentalGroup y (Iso.refl _) G σ` on `F_s` (by `galoisAct`).

## Proofs

- `galoisFiberUpperStarModuleIso` is a composite of two isomorphisms of weil-conjectures, as
  described above.
- `toPresheafFiber_galoisFiberUpperStarModuleIso_inv`: rewrite the germ through the unit with
  weil-conjectures' `Etale.unit_app_toPresheafFiber_upperStarCompSheafFiberIso_hom` and
  through the universe lift with `toPresheafFiber_uliftSheafFiberIso_hom_app`; the element form
  follows by applying both sides to `t`.
- `galoisFiberUpperStarModuleIso_inv_presheafFiber_galoisOverHom`: germs generate the stalk
  (`toPresheafFiber_jointly_surjective`; the forgetful functor of `ModuleCat` preserves the
  filtered colimits of the relevant size), so it suffices to treat the germ of `t ∈ F(V)` at
  `v`. The map of stalks sends it to the germ of `t` at `Spec σ ≫ v`
  (`presheafFiber_pointSmallEtalePrecompHom_apply`); the Galois action on the fibre of `h^* F`
  sends the germ at `w` to the germ at `σ • w` (`fiberRepresentation_toPresheafFiber`); and the
  point of `V ×_X Spec L` corresponding to `Spec σ ≫ v` is `σ` applied to the point
  corresponding to `v` (`pointSmallEtaleFiberEtaleIso_inv_app_galoisOverHom`). The proof is that
  of the Library's `galoisFiberUpperStarIso_inv_presheafFiber_galoisOverHom` with `Λ`-modules
  in place of abelian groups.
- `fiberEquiv_toPresheafFiber`: unfold `fiberEquiv` and use weil-conjectures'
  `IsFiniteLocallyConstantSheaf.stalkEquiv_toPresheafFiber` and
  `FiniteLocallyConstant.stalkEquiv_toPresheafFiber`.
- `fiberEquiv_presheafFiber_precomp`: reduce to a germ of `t ∈ F(V)` at `v` as above. The map of
  stalks sends it to the germ at `a ≫ v`, which `fiberEquiv` sends to `(a ≫ v) ≫ t̃`, where
  `t̃ : V ⟶ P` corresponds to `t`; the germ at `v` goes to `v ≫ t̃`, and composition is
  associative.
- `specMap_comp_pointOfAlgebra` is weil-conjectures' `FiniteEtale.specMapIso_hom_comp_pointOfAlgebra`.
- `galoisAct_galoisToFundamentalGroup`: by `galoisAct_eq_fiberEquiv` it suffices to compare
  points of the geometric fibre of `P`, which are determined by their underlying morphisms
  (`FiniteEtale.fiber_ext`). By weil-conjectures' `galoisToFundamentalGroup_smul`, the image of
  `σ` acts on the fibre as `galoisToAut y σ`, precomposition with `Spec σ`; by
  `fiberEquiv_presheafFiber_precomp` so does the map of stalks.
- `galoisAct_comm_of_isPretransitive`: transport `φ` through `fiberEquiv` to a map `ψ` between
  the geometric fibres at `s` of the representing finite étale schemes. By
  `galoisAct_eq_fiberEquiv`, `ψ` commutes with `ρ(H)`; by `map_smul_of_map_smul_comp`
  (`Langlands.CategoryTheory.Galois.FiberEquivariance`), applied to the fibre functor at `s` on
  the Galois category of finite étale `Y`-schemes (a Galois category with this fibre functor
  because `Y` is connected), it commutes with `G`; transport back.
- `galoisFiberUpperStarModuleIso_hom_fiberRepresentation`: by
  `galoisAct_galoisToFundamentalGroup` the right-hand side is the map of stalks given by
  `Spec σ`; apply the inverse of `galoisFiberUpperStarModuleIso` to both sides and use
  `galoisFiberUpperStarModuleIso_inv_presheafFiber_galoisOverHom`.

## Declarations used

From the Library:

- `Langlands.Correspondence.Laumon.TorsionBoundaryConjugation` (namespaces
  `AlgebraicGeometry.Scheme` and `Langlands.Henniart.Laumon`): `pointSmallEtalePrecompHom`,
  `presheafFiber_pointSmallEtalePrecompHom_apply`, `galoisOverHom_left_comp`,
  `pointSmallEtaleFiberEtaleIso_inv_app_galoisOverHom`, and, for comparison,
  `galoisFiberUpperStarIso`;
- `Langlands.Sheaf.PointActionModules`: `fiberRepresentation`,
  `fiberRepresentation_toPresheafFiber`;
- `Langlands.CategoryTheory.Galois.FiberEquivariance`:
  `CategoryTheory.PreGaloisCategory.map_smul_of_map_smul_comp`.

From weil-conjectures: `AlgebraicGeometry.Scheme.galoisPoint`, `galoisPointAct`,
`galoisOverHom`, `specAlgebraMap`, `pointSmallEtale`, `pointSmallEtaleFiberEtaleIso`,
`Etale.upperStar`, `Etale.upperStarLowerStarAdjunction`, `Etale.upperStarCompSheafFiberIso`,
`Etale.unit_app_toPresheafFiber_upperStarCompSheafFiberIso_hom`,
`GrothendieckTopology.Point.uliftSheafFiberIso`,
`toPresheafFiber_uliftSheafFiberIso_hom_app`,
`IsFiniteLocallyConstantSheaf` with `toFLC`, `stalkEquiv`, `stalkEquiv_toPresheafFiber` and
`galoisAct`, `FiniteLocallyConstant.stalkEquiv`, `FiniteLocallyConstant.stalkEquiv_toPresheafFiber`,
`FiniteEtale.equivalenceFiniteLocallyConstant`, `FiniteEtale.fiber`, `FiniteEtale.fiber_ext`,
`FiniteEtale.pointOfAlgebra`, `FiniteEtale.specMapIso_hom_comp_pointOfAlgebra`,
`FiniteEtale.galoisToFundamentalGroup`, `FiniteEtale.galoisToFundamentalGroup_smul`.

From Mathlib: `CategoryTheory.PreGaloisCategory.IsFundamentalGroup`, `IsNaturalSMul`,
`IsConnected`; `CategoryTheory.GrothendieckTopology.Point.toPresheafFiber_jointly_surjective`;
`ModuleCat`; `CategoryTheory.Limits.preservesFilteredColimitsOfSize_shrink`.

## Source

SGA 1 (Grothendieck, *Revêtements étales et groupe fondamental*, recomposed edition
arXiv:math/0206203v2), Exposé V, §7, printed p. 115; Proposition 6.9, printed p. 113;
Proposition 8.2, printed p. 117.
