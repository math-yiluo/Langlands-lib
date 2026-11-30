# Maps out of a filtered representation that vanish on graded pieces

Module
`Langlands.Representation.Filtration.StepVanishing`, namespace
`Langlands.RepFunctorFiltration`.

## Provenance

This module is internal: it is elementary linear algebra about the published finite filtrations
`RepFunctorFiltration F n` (module `Langlands.Representation.Filtration.Definitions`). A
filtration of this kind is a chain of subfunctors `step 0 ≤ … ≤ step n` of a functor
`F : C ⥤ Rep R G`, with `step 0 = ⊥` and `step n = ⊤` at every object, and graded pieces
`graded j = step (j+1) / step j`. The module is used by the module
`Langlands.Representation.Exponents.MaximalLeviBlockFullness`, part of the proof of Renard,
*Représentations des groupes réductifs p-adiques* (2026), VII.1.3, Corollary (iii), printed
pp.226–227 / PDF pp.232–233. That module applies it to the geometric-lemma filtration of
`r_P i_P` (Renard VI.5.1): when the maps from all graded pieces but one vanish, a map
`r_P i_P X → X'` is determined by the map it induces on the remaining piece.
All results below are proved, and the only axioms are `propext`, `Classical.choice` and
`Quot.sound`.

## Definitions

Fix `s : RepFunctorFiltration F n`, an object `X`, a representation `W` and a map
`h : F X ⟶ W`.

- `s.Kills X h t` (for `t : Fin (n + 1)`): `h` vanishes on `(s.step t).obj X`.
- `s.descendGraded X h j hh` (for `j : Fin n` and `hh : s.Kills X h j.castSucc`): the map
  `(s.graded j).obj X ⟶ W` induced by `h` on `step (j+1) / step j`, defined by
  `Submodule.liftQ`. `descendGraded_projection` says that it sends the class of `v` to `h v`.

## Results

- `kills_succ_of_descendGraded_eq_zero`: if `h` kills step `j` and the descended map is
  zero, then `h` kills step `j+1`.
- `kills_zero`: every `h` kills step `0`, because `step 0 = ⊥`.
- `eq_zero_of_kills_last`: if `h` kills step `n`, then `h = 0`, because `step n = ⊤`.
- `kills_of_graded_below` (Claim A): suppose every map `(s.graded j).obj X ⟶ W` with
  `j.castSucc < t` is zero. Then every `h` kills step `t`. Proof by induction on `t`, using
  the first two results.
- `eq_zero_of_kills_of_graded_above` (Claim B): suppose `h` kills step `t`, and every map
  `(s.graded j).obj X ⟶ W` with `t ≤ j.castSucc` is zero. Then `h = 0`. Proof: by induction,
  `h` kills every step `t' ≥ t`, in particular step `n`.
- `graded_hom_eq_zero_of_iso`: let `θ : s.graded j ≅ P` be a natural isomorphism, and suppose
  every map `P X ⟶ W` is zero. Then every map `(s.graded j).obj X ⟶ W` is zero. Proof: such a
  map is `θ.hom ≫ (θ.inv ≫ f)`.
