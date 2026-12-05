# Finite Weil values of a Mumford homomorphism as point comparisons on `A`

Let `A` be an abelian scheme over `Spec ℂ` with dual presentation `W`, and let `L`
be a line bundle on `A`. This module moves the finite-point description of the
finite Weil pairing, `finiteWeilValue_unit_eq_pointComparison`, from the
self-product `Spec ℂ ×_ℂ A` to `A` itself. For the Mumford homomorphism
`φ_L = lineBundleMumford P A W L`, it replaces the dual point family of `φ_L(v)` by
any line bundle `N` with the class of `t_v^* L ⊗ L⁻¹`. This is the form used by
`ComplexAppellHumbertWeil`, where all comparisons are made at complex points of `A`.

## Translations

- `complexBase_unique`: `Spec ℂ` has exactly one point.
- `complexTranslation v` is the translation `x ↦ v + x` of the underlying scheme of
  `A` by a complex point `v`, defined with the group law of `A`.
  `comp_complexTranslation` and `point_comp_complexTranslation` compute it on
  families of points and on complex points: `q ≫ t_v = v · q`.

## Weil values

- `levelWeil_eq_unitAut`: let `x, y` be complex points of the `n`-torsion of `A`
  (`GroupScheme.Tate.Level`). Let `N` be a module on `A` whose pullback along
  `r : Spec ℂ ×_ℂ A → A` is isomorphic to the dual point family of `lam(y)`, and
  let `α : [n]^* N ≅ 𝒪_A`. Then the underlying unit of
  `finiteWeilLevelBilinearMap … n complexTest x (lam(y))` is the scalar
  (`structureAutScalar`) of `equalCompositeUnitAut [n] 0 x h α`. This
  automorphism of `𝒪_{Spec ℂ}` compares the evaluations of `α` at the origin and at
  `x`, which have the same image `0` under `[n]`.

  The proof applies `finiteWeilValue_unit_eq_pointComparison` to the
  trivialization of the pullback along the self-product multiplication map `p`
  obtained from `e` and `α`. The commuting square `p ≫ r = r ≫ [n]`
  (`homFamilySpaceMap_snd`) and `equalCompositeUnitAut_square` then reduce the
  comparison on the self-product to the comparison on `A`.
  `equalCompositeUnitAut_congr` finally identifies the family points over the
  unit and over `x` with the points `0` and `x` of `A`.
- `isoClass_dualPointFamily_lineBundleMumford`: the class of the dual point family
  of `φ_L(v)` is the pullback along `r` of the class of `t_v^* L ⊗ L⁻¹`. It uses
  the description of `φ_L` by the Mumford scheme map
  (`lineBundleMumford_parameterMap_eq`) and the class of the Mumford family over a
  one-point base (`familyPointClass_mumfordSchemeMap_of_unique`). The class of the
  pullback of `L` along a map factoring through `Spec ℂ` is trivial.
- `nonempty_dualPointFamily_iso`: for a period `y` and `v = exp(y / n)`
  (`u.periodTorsionMap n hn y`), every line bundle `N` with the class of
  `t_v^* L ⊗ L⁻¹` has pullback along `r` isomorphic to the dual point family of
  `φ_L(v)`.
- `nonempty_multiplication_trivialization`: if `v` is an `n`-torsion point and `N`
  has the class of `t_v^* L ⊗ L⁻¹`, then `[n]^* N` is trivial. The proof pulls back
  the trivialization `dualKernelPullbackModuleIso` of the dual point family along
  the self-product multiplication, which applies because `φ_L(v)` is `n`-torsion
  (`torsion_dualSchemeMap_eq_origin`). It then transports this along the square
  `p ≫ r = r ≫ [n]` and the isomorphism `r`.
- `exists_translationDifference`: some line bundle has the class of
  `t_v^* L ⊗ L⁻¹`.

## Sources

The finite-point description of the Weil pairing is
`finiteWeilValue_unit_eq_pointComparison`, the Cartier character description in
Edixhoven, van der Geer and Moonen, *Abelian Varieties*, Chapter VII, §§7.4–7.5
and Chapter XI, §11.11. The identification of `φ_L(v)` with the class of
`t_v^* L ⊗ L⁻¹` is the definition of `φ_L` in D. Mumford, *Abelian Varieties*
(Oxford University Press, 1970), §6, Corollary 4, printed pp. 59–60 (literature ID
`mumford-abelian-varieties-full-scan`, PDF pp. 34–35). The results here restate
these on `A` and are not taken from a source.
