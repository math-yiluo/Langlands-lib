# Strong regularity in the auxiliary group over a strongly `G`-regular point

Module `Langlands.Endoscopy.Global.AuxiliaryStronglyRegularProof`. It proves
`Langlands.Endoscopy.Global.Realization.Auxiliary.StronglyRegularStatement` (module
`Langlands.Endoscopy.Global.SetupChange`) as the theorem
`Langlands.Endoscopy.Global.Realization.Auxiliary.stronglyRegularStatement`.

The statement: let `F` be a number field, `S : Setting F`, `D : S.Datum`,
`R : Realization D`, `A : R.Auxiliary`, and let `v` be a place. Let `y ∈ G̃'(F_v)` be a point
of the local target component `A.localTarget v` that lies over a strongly `G`-regular point
(`A.OverStronglyRegular v y`). That is, for some admissible torus `e : R.AdmissibleTorus v`
and `t` in its source torus `T' ⊆ G'_v`, the projection of `y` to `G'(F_v)` is `t`, and the
image `e(t)` in `G*_v(F_v)` is strongly regular (its full centralizer is a torus). Then `y` is
strongly regular in `G̃'_v`: it is semisimple and its full centralizer is a torus. The
mathematical argument is the one outlined in `SetupChange.md` ("Strong regularity
upstairs"): the centralizer of `t` in `G'` is `T'`, and its inverse image in `G̃'` is a torus
that is the centralizer of `y`.

Below, `Ē` is the algebraic closure of `F_v`, and a subscript `Ē` denotes base change along
`algebraBaseMap (AtPlace F v) (AlgebraicClosure (AtPlace F v))`.

## Generic lemmas on normalizing points

For a commutative subgroup `j : T → G` over a scheme and a rational point `n` of `G`,
`IsNormalizingPoint j n σ` says that conjugation by `n` restricts to `T` as the automorphism
`σ`.

- `comp_innerIso_hom_of_torusPoint`: conjugation by a point of `T` is trivial on `T`.
- `eq_refl_of_isNormalizingPoint_torusPoint` and `eq_refl_of_isNormalizingPoint_of_comp_eq`: if
  `j` is a monomorphism, a point of `T` normalizes `T` only through `σ = id`.
- `comp_groupHom_eq_of_isNormalizingPoint`: if `n` normalizes `T` through `σ` and commutes with
  the image of a point `s` of `T`, then `σ(s) = s`. This uses `comp_innerIso_hom` and cancels
  the monomorphism `j`.
- `commute_of_isNormalizingPoint`: conversely, if `σ(s) = s`, then `n` commutes with `j(s)`.
- `comp_groupHom_conj_eq`: if `σ(s) = s` and `φ : T₁ ≅ T₂`, then `φ⁻¹σφ` fixes `φ(s)`.

## The steps

1. `Realization.AdmissibleTorus.mem_range_of_commute`. Over `Ē`, a point `g` of `G*_v`
   commuting with `e(t)` lies in the target torus of `e`. The full centralizer of `e(t)` is a
   torus, so `Descent.pointCentralizer_le_range_of_isTorus` puts the centralizer of `e(t)` in
   the target torus. `Descent.mem_range_baseChange_of_commute` carries this to `Ē`.
2. `Realization.AdmissibleTorus.eq_refl_of_isNormalizingPoint`. Over `Ē`, let `n ∈ G'_v(Ē)`
   normalize `T'_Ē` through `σ` and commute with `t`. Then `σ = id`.
   - First, `σ` fixes `t` (`comp_groupHom_eq_of_isNormalizingPoint`).
   - The local dual model of `G'` (`(R.localDualModel v).compare`) turns `(n, σ)` into an
     element `x'` of the dual group of `G'_v` that induces `σ` on the dual torus.
     Admissibility of `e` (`e.admissible`) gives `x` in the dual group of `G` that matches the
     dual tori. The conjugate `x x' x⁻¹` lies in the dual group of `G`
     (`R.dual_le`, `S.dual_eq_galois`, `Data.dual_weilPullback`) and induces
     `σ'' = φ⁻¹σφ` on the dual torus, where `φ` is the base change of `e.iso`.
   - The local dual model of `G*` (`(S.localDualModel v).compare`) then gives a point `g` of
     `G*_v(Ē)` normalizing the target torus through `σ''`.
   - `σ''` fixes `φ(t)` (`comp_groupHom_conj_eq`), so `g` commutes with `e(t)`
     (`commute_of_isNormalizingPoint`), and step 1 puts `g` in the target torus.
   - Then `σ'' = id` (`eq_refl_of_isNormalizingPoint_of_comp_eq`), and hence `σ = id`.
3. `Realization.AdmissibleTorus.pointCentralizer_le_range`. The centralizer of `t` in `G'_v`
   is contained in the source torus on every test scheme. `Ē` is fpqc over `F_v`
   (`fieldExtension_fpqc`), so by `SubgroupFunctor.baseChange_le_range_iff` it suffices to
   prove this after base change to `Ē`. There `G'_Ē` is connected reductive
   (`connectedReductiveFieldExtensionStatement`), `T'_Ē` is a maximal torus
   (`geometric_isMaximalTorus`), and it is split (`toriAreSplit_of_isSepClosed`).
   `WeylRegularCentralizer.pointCentralizer_le_range` then applies, with its Weyl-stabilizer
   hypothesis supplied by step 2.
4. `Realization.Auxiliary.stronglyRegularStatement`. The localized auxiliary extension
   `G̃'_v → G'_v` restricted to the relevant component is a central quotient by an induced
   torus (`componentQuotient`). `A.extension.localizes` identifies its target, through an
   isomorphism `ψ`, with `R.localGroup v` compatibly with the projection of `y`. So the image
   of `y` is `t`, and by step 3 the centralizer of that image lies in the source torus.
   `Descent.isTorus_fullCentralizer_of_centralQuotient` then shows that the full centralizer
   of `y` is a torus. For semisimplicity, `semisimple_map_iff` reduces to the image of `y` in
   the quotient. That image is the image of `t` under the closed embedding of `T'` composed
   with `ψ⁻¹`, so it lies in a torus over `Ē`, and `Component.semisimple_of_inGeometricTorus`
   applies.

The theorem `eq_refl_of_isNormalizingPoint` is elaborated with `maxHeartbeats 400000`.
