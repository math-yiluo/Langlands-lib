# The principal endoscopic datum and the proper terms

In Arthur, *A stable trace formula I*, §4 (pp. 57–58), the set `E_ell(G, V)` of elliptic
endoscopic data contains the datum `G*` of the quasi-split inner form: the subgroup is
the whole L-group `ᴸG` and `s = 1`. The stabilization treats this term separately. Every other
term, with `G' ≠ G*`, is proper, and the induction runs over these proper terms. This module
defines the principal datum in the global setting `Setting` and gives the condition on a realized
datum that the induction order of `Langlands.Stabilization.Geometric.GlobalKGroup.Smaller`
needs.

## Principal data

* `Setting.Datum.IsPrincipal D` says `D.datum.group = ᴸG` (the Weil form `S.L`, untwisted).
* `Setting.Datum.isPrincipal_iff_dual`: `D` is principal iff its dual group `Ĝ' = 𝒢' ∩ Ĝ`
  is all of `Ĝ`. If `Ĝ' = Ĝ`, then every `x = (g, w) ∈ ᴸG` is `(x · c(w)⁻¹) · c(w)`, where
  `c` is the continuous section of `𝒢' → W` given by the field `split`. Here
  `x · c(w)⁻¹ ∈ Ĝ = Ĝ'`.
* `IsPrincipal.s_mem_center`: for a principal datum, `s ∈ Z(Ĝ)`. By the field `dual_eq`,
  `Ĝ = Ĝ'` is the identity component of the centralizer of `s` in `Ĝ`, so `s` commutes
  with `Ĝ`.
* `IsPrincipal.equivalent`: two principal data are equivalent, by `x = 1` and
  `z = s₁ s₂⁻¹ ∈ Z(Ĝ)`. `IsPrincipal.of_equivalent`: a datum equivalent to a principal one
  is principal, because conjugation by an element of `Ĝ ⊂ ᴸG` preserves `ᴸG`.
  `not_isPrincipal_of_not_equivalent` combines the two.
* `Setting.principal S : S.Datum` is the principal datum `(G*, ᴸG, 1)`. Its subgroup is `ᴸG`,
  `s = 1`, and all its cocycles are trivial. Its section of `ᴸG → W` is
  `w ↦ (c(π(w)), w)`, where `c` is the continuous section of the Galois form given by the
  field `section_exists` of the dual model `S.dualModel` of `G*` and `π : W → Gal(F̄/F)` is
  the projection. `dual_eq` holds because `Ĝ` is connected (the field `connected` of
  `MatrixLGroup`). `principal_isPrincipal` holds by definition, and
  `Datum.isPrincipal_iff_equivalent` says a datum is principal iff it is equivalent to
  `S.principal`.

## The proper terms

`Realization.PrincipalStatement` is the proposition that a datum `D` realized by a group
`G'` isomorphic to `G*` is principal. This file states it and does not prove it. The
mathematical argument: an isomorphism `G' ≅ G*` gives equal ranks and equal numbers of
roots. Through the dual models `R.dualModel` and `S.dualModel` (maximal dual tori whose roots
are the coroots), it then gives `dim Ĝ' = dim Ĝ`. The group `Ĝ'` is a connected closed
subgroup of the connected group `Ĝ`, so `Ĝ' = Ĝ`, and `isPrincipal_iff_dual` applies.

Consequences, proved here:

* `Realization.isEmpty_iso_of_not_isPrincipal`: given `PrincipalStatement`, the group
  realizing a datum that is not principal is not isomorphic to `G*`.
* `Realization.QuasiSplitAuxiliary.smaller_of_not_isPrincipal`: given the statements
  `Realization.DerivedDimensionStatement` and
  `Realization.QuasiSplitAuxiliary.DerivedDimensionStatement` of the module
  `Langlands.Endoscopy.Global.AuxiliaryInduction`, together with `PrincipalStatement`,
  quasi-split auxiliary data `G̃'` for a datum that is not principal satisfy
  `A.H.Smaller S.G`. This is `QuasiSplitAuxiliary.smaller` with its hypothesis
  `G quasi-split → G* ≇ G'` discharged.
* `Realization.QuasiSplitAuxiliary.smaller_of_not_equivalent`: the same conclusion for a datum
  that is not equivalent to `S.principal`.
