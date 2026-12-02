# Splitting the counit at an isolated support point

`Langlands.Henniart.Laumon.isolatedSupportCounitSplit` proves
`IsolatedSupportCounitSplitStatement` in universe `u`. It gives a section of the pullback of
the proper adjunction counit at the specified geometric point. This is the geometric-fibre
step in Laumon (1987), proof of Lemme (2.5.3.2), printed p. 167. The classical torsion
proper base-change reference is SGA 4, Exposé XII, Théorème 5.1(iii) and
Corollaire 5.2(iii). The Lean proof uses the rational adic base-change theorem for the
`ℚ̄ℓ` coefficients of the statement. [Statement and source discussion](IsolatedNearbyCyclesSummandReductionStatement.md)

## The geometric fibre

Write `y = z ≫ p`, `X = Z ×_Y Spec F`, and let `a` and `q` be the projections to `Z`
and `Spec F`. The lift `s` of `z` is a closed immersion because it is a section of the
separated morphism `q`. At the closed image point `z̄` of `z`, the residue field is finite
and purely inseparable over the separably closed base field, so its extension over the
residue field of `p(z̄)` is purely inseparable as well. The corresponding spectrum map is
universally injective. The pullback carrier description by spectra of residue-field
tensor products then shows that the image of `s` is the only point of `X` over `z̄`.

The inverse image `U'` of the isolating open contains the image of `s`. Every point of
`U'` outside that image maps into `U` and lies over `p(z̄)`, with image in `Z` different
from `z̄`. The isolation hypothesis gives zero geometric stalks there for
`K = La^* G`. Derived pullback preserves bounded constructibility. The support criterion
`exists_isConstructible_support` therefore gives a zero restriction of `K` to the
overlap of `U'` and the open complement of `s`.

## The splitting and the comparison of counits

Weakly étale base change along `U' ↪ X` and the open–closed triangle show that the
closed unit `K ⟶ Rs_* Ls^* K` restricts to an isomorphism on `U'`. Its target vanishes
on the closed complement of `U'`, so the open–closed triangle identifies the target with
extension by zero of its restriction to `U'`. Transposing the inverse of the
restricted unit under the open extension-by-zero adjunction gives a section of the
unit on `X`.

Since `s ≫ q` is the identity, the composite pullback `Ls^* Lq^*` is an equivalence.
Its counit, together with the invertible counit of `Ls^* ⊣ Rs_*`, gives invertibility of
the `Ls^*`-image of the fibre counit on `Rs_* Ls^* K`. Naturality along the section of
the closed unit then gives a section of `Ls^*` of the fibre counit at `K`.

The theorem `isIso_baseChangeMap_app_padicAlgCl_of_isProper` makes the base-change map at
`G` invertible. The mate identity `map_baseChangeMap_app_comp_counit_ambient` identifies
the pulled-back original counit with the split fibre counit through that isomorphism
and the pullback comparison. The composite pullback `Ls^* La^*` is naturally isomorphic
to `Lz^*`, which gives the splitting for the stated map.
