# Invertibility of the comparison with the fixed torus over the regular locus

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §4.8, pp. 67–68, compares the regular centralizer `J` of a parameter
`a` with its finite type Néron model `J♭`. The comparison `J → J♭` is an
isomorphism over the open `U`, the preimage under `a` of the regular locus.
Corollary 4.8.1 identifies `J♭` with the fixed points of the Weyl group in the
Weil restriction of the torus from the normalized cameral curve. This module
proves invertibility over `U` for every homomorphism into this fixed torus
that agrees with the regular torus chart on the basis characters: a "chart
map" in the sense of `UnitRestriction.IsChartMap`. For example,
`SplitComponent.isChartMap_fixedMap` shows that `SplitComponent.fixedMap` is
such a map. Ngô gets the isomorphism over `U` from the construction of the
Néron model. The proof here is derived: it tests points of the base change on
an étale cover.

## Characters and a dual basis

`R : RootDatum L M N` is a root datum and `b : Module.Basis I ℤ N` a finite
basis of cocharacters. The characters `R.toPerfPair.symm (b.coord i)` form the
dual basis of `M`.

- `dualBasisHom R b u`: the homomorphism `Multiplicative M →* Γ` into a
  commutative group sending `m` to `∏ i, u i ^ ⟪m, b i⟫`.
- `dualBasisHom_coord`: it takes the value `u i` on the `i`-th dual basis
  character.
- `dualBasis_hom_ext`: two homomorphisms `Multiplicative M →* Γ` that agree on
  the dual basis characters are equal. The proof expands a character in the
  basis `b.dualBasis.map R.toPerfPair.symm`.

## Fixed points of the induced action

The setting is general: `p : Z ⟶ Y` is a morphism, `E : UnitRestriction p J`
represents the restricted units, `σ : G →* Aut (Over.mk p)` is a deck action,
`U₀ : PowerCoordinates J K I` is a set of power coordinates, and
`ρ : Representation ℤ G N`. The action `E.inducedAction σ U₀ b ρ` on `K`
combines inverse deck pullback with `ρ` written in the basis `b`.

- `UnitRestriction.sheetValue_restrict`: restricting a test along `t` restricts
  the value on the sheet of the composite lift.
- `UnitRestriction.deckSheet_eq_sheet`: the sheet of `l ≫ σ g` translated by
  `g` is the sheet of `l`.
- `UnitRestriction.sheetValue_inducedAction`: each coordinate of a translate
  under the induced action is a product of powers of the coordinates on the
  translated sheet, with exponents the matrix of `ρ g` in the basis `b`.
- `UnitRestriction.sheetValue_translate_of_fixed`: at a point fixed by the
  induced action, the coordinates on the sheet of `l ≫ σ g` are these products
  of the coordinates on the sheet of `l`.
- `UnitRestriction.fixed_ext`: suppose the restriction `p ∣_ O` is étale and
  `σ` acts transitively on geometric fibres over `O` (`DeckTransitive σ O`).
  Then two fixed points over a test that maps into `O` are equal once their
  coordinates agree on the sheet of one lift `l`. The proof uses
  `power_sheet_ext`, which reduces equality to every coordinate on every lift
  after base change. By `DeckTransitive.hom_ext`, two lifts agree locally up to
  a deck translation `g`. `sheetValue_translate_of_fixed` then expresses the
  coordinates on the translated lift through those on `l`.

## Bijectivity and invertibility over the regular open

Now `p` is `ν ≫ (splitCameralCover X P π a).hom` for a morphism `ν` to the
split cameral cover, `T₀ : RegularTorusChart rs π P J₀ M` is a regular torus
chart, and `Q : PowerCoordinates K W G` has a finite group `G`. The map
`j : centralizer X J₀ a ⟶ Q.fixedGroup (E.inducedAction σ U₀ b ρ)` satisfies
the hypothesis `hc` that `j ≫ Q.fixedInclusion _` is a chart map.

- `UnitRestriction.bijective_of_chartMap`: suppose `p ∣_ regularOpen X rs a`
  is étale and the deck action is transitive over the regular open. Then
  composition with `j` is bijective on points over every test `V` mapping into
  the regular open that has a lift `l` to the cover. Injectivity follows from
  `hc`, `dualBasis_hom_ext` and injectivity of the chart
  `T₀.chart X a V (ofLift ν hr l)`. For surjectivity, a fixed point `w` gives
  the character `dualBasisHom` of its coordinates on `l`. The preimage of this
  character under the chart is a point of the centralizer whose image under `j`
  has the same coordinates on `l`. Its image is then `w`, by `fixed_ext` and
  because the inclusion of the fixed group is a monomorphism.
- `UnitRestriction.isIso_of_chartMap`: if in addition
  `p ∣_ regularOpen X rs a` is surjective, then the base change of `j` to the
  regular open is an isomorphism:
  `IsIso ((CommGroupScheme.baseChange (regularOpen X rs a).ι).map j)`. The
  single morphism `p ∣_ regularOpen X rs a` is an étale cover of the regular
  open, and `isIso_of_baseChange_etaleCover` reduces the claim to the base
  change along this cover. Every test over the preimage of the regular open
  has the tautological lift, so `bijective_of_chartMap` applies, and Yoneda
  gives invertibility.

## On the marked component

`A : SplitComponent X π F α hπ a t r L` is the marked component of the
normalized split cameral cover. `E : UnitRestriction A.projection.left J`,
`U : PowerCoordinates J K I` and `Q : PowerCoordinates K V L.2` are as in
`ComponentFixedNorm`, and `A.fixedAction δ E U b` is the action of the
stabilizer `L.2` defining `J♭ = Q.fixedGroup (A.fixedAction δ E U b)`.

- `SplitComponent.isIso_regular_of_chartMap`: let `X` be a smooth proper
  geometrically connected curve over a perfect field `k`, with `π` and `P`
  finite, `π` étale over `rs` and `P` étale. Assume the actions satisfy
  `SimplyTransitiveOver X rs π α` and `F.IsSplitting`, and the mark lies over
  `rs`. Then every `j` into `J♭` such that `j ≫ Q.fixedInclusion _` is a
  chart map for `A.toSplit` becomes an isomorphism after base change to
  `regularOpen X rs a`. The inputs of `isIso_of_chartMap` come from the
  following results. `SplitComponent.etale` gives étaleness. Surjectivity
  comes from `SplitComponent.curve` (the component is finite, flat and
  surjective over the curve) restricted to the open. Transitivity comes from
  `SplitComponent.torsor`.
- `SplitComponent.regularFixedIso`: under the same hypotheses, the
  isomorphism over the regular open between the base changes of the
  centralizer `centralizer X J₀ a` and of `J♭` along the inclusion of
  `regularOpen X rs a`. It is defined as `asIso` of the base change of `j`, made
  invertible by `isIso_regular_of_chartMap`. This is the Lean form of Ngô's
  isomorphism `J_a → J♭_a` over `U`. `SplitComponent.regularFixedIso_hom`
  records that its forward map is the base change of `j`, by definition.
