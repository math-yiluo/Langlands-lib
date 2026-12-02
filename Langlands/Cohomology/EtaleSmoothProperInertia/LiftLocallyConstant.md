# Finite local constancy of the coefficient lift

The module `Langlands.Cohomology.EtaleSmoothProperInertia.LiftLocallyConstant`
relates two notions of finite local constancy:

- the Library's predicate `IsFiniteLocallyConstantEtaleSheaf` (module
  `Langlands.Cohomology.EtaleFiniteness.ProperStatement`): every point of `X`
  lies in the image of an étale `U ⟶ X` over which the sheaf of `R`-modules is
  isomorphic to a constant sheaf with finite value;
- the predicate `Scheme.IsSetFLC` of weil-conjectures, for the lift
  `sheafLift R X` of `Langlands.Geometry.EtaleCoefficientUniverseLift`. It asks
  that the underlying sheaf of sets be constant on the members of an étale
  cover, with finite stalks at every geometric point.

It is internal and asserts no result from the literature.

## Declarations

- `sheafLiftConstantSheafIso`: the lift of the constant sheaf on a module `M` is
  the constant sheaf on the lifted module (`sheafComposeNatIso`, since the lift
  commutes with sheafification).
- `upperStarSheafLiftIsoConstant`: if `𝓜` restricted to an étale `U ⟶ X` is
  isomorphic to the constant sheaf on `M`, then the pullback
  `(U ⟶ X)^*` of the lift of `𝓜` is the constant sheaf on the lift of `M`. It
  uses `inverseImageLiftUpperStarIso` and the Library's
  `inverseImageIsoRestriction`.
- `isSetFLC_sheafLift`: if `IsFiniteLocallyConstantEtaleSheaf 𝓜`, then
  `Scheme.IsSetFLC ((sheafLift R X).obj 𝓜)`.

## Proof of `isSetFLC_sheafLift`

Choose for every point `x` an étale `U_x ⟶ X` covering `x` and a trivialization
of `𝓜` on `U_x` with finite value `M_x`. These form an étale cover of `X`
(`Scheme.Cover.mkOfCovers`).

- Constancy: on each `U_x` the pullback of the lift is constant by
  `upperStarSheafLiftIsoConstant`. weil-conjectures'
  `Scheme.isConstant_over_iff_upperStar` turns this into constancy of the
  restriction to `U_x`, and forgetting to sets preserves constancy.
- Finite stalks: a geometric point `s` of `X` lands in the image of some `U_x`,
  so it factors as `s' ≫ (U_x ⟶ X)`. This lift of a geometric point along an
  étale morphism whose image contains it is weil-conjectures'
  `AlgebraicGeometry.Scheme.exists_comp_eq_of_etale` (module
  `WeilConjectures.ConstructibleSheaf.FiniteEtalePushforward`).
  The stalk of the lift at `s` is the stalk of its pullback to `U_x` at `s'`
  (`Etale.upperStarCompSheafFiberIso`). That is the stalk of a constant sheaf,
  the lift of `M_x` (`sheafFiberConstantSheafIso`), which is finite. Stalks
  commute with forgetting to sets (`sheafFiberCompIso`). For sets, finitely
  generated means finite (`ConcreteCategory.isFinitelyGenerated_iff_finite`).
