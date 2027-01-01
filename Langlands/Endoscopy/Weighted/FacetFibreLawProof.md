# Cross-field equality of Iwasawa height laws

`Langlands.Endoscopy.Weighted.Facet.fibreLaw` proves `FibreLawStatement` from
`FacetHeightLawInputs`. For each height `H`, the proportion of the grade
kernel on which `m g y` has height `H` agrees with the corresponding proportion
for `m' g' y'` in the other field. Each proportion uses Haar measure divided
by the mass of its own grade kernel.

The proof uses the Iwahori–Hecke approach of Waldspurger, *Endoscopie et
changement de caractéristique, intégrales orbitales pondérées* (2009),
§4.4, Proposition 4.5 and Corollary 4.6. The Lean statement treats all the
rational positions allowed by `t.Position` and uses graded translations and
grade kernels.

1. `fibreLawStatement_iff.mpr` absorbs the compact factors into the
   translations. On each grade `d`, the map for `m g` is the action of `g`
   followed by `τ d`. Equality of the grade permutations makes this the same
   map as for `m' g'`. The compact factors have zero central height, so the
   two products still have central heights given by the same `b`.
2. `fibreLaw_translation_of_hecke` applies `heckeIndex` in the first field
   to obtain an adapted point `c₀` and indices with the prescribed grade maps
   and central displacement. These conditions only involve common data, so
   the same witnesses work in the second field.
3. Applying `heckeFormula` once in each field with those witnesses identifies
   both proportions with
   `(t.formula v₀ c₀ e T l₄ n₅ (n₂⁻¹ * n' * n₁) n₁).coeff H`.
   This proves equality without comparing the total Haar masses across fields.
