# Points of integral schemes from embeddings of their function fields

The module `Langlands.Correspondence.Laumon.FunctionFieldPoints` works with the points
`Spec.map α ≫ X.fromSpecStalk (genericPoint X) : Spec Ω → X` of ring maps `α : κ(X) → Ω`.

- `specMap_comp_fromSpecStalk_genericPoint`: such a point factors through the local ring at any
  point `x`, by the restriction of `α` to `𝒪_{X,x}` (`Scheme.SpecMap_stalkSpecializes_fromSpecStalk`).
- `specMap_comp_fromSpecStalk_genericPoint_comp`: followed by `f : Y ⟶ X` mapping generic point to
  generic point, the point of `τ : κ(Y) → Ω` is the point of `τ ∘ functionFieldMap f`
  (`Scheme.SpecMap_stalkMap_fromSpecStalk`).
- `pointRingHom_specMap_comp_fromSpecStalk`: the ring map of the point of `α : 𝒪_{P,p} → Ω` on a
  global section `c` is `α (germ c)` (`Scheme.fromSpecStalk_toSpecΓ`).
- `specMap_algebraMap_comp_fromSpecStalk_eq_gmEndPoint`: for a `κ(ℙ¹)`-algebra structure on `Ω̄`
  extending `𝒪_{ℙ¹,e} → endRing κ → endField κ → Ω̄` (`e = 0, ∞`), the point of `κ(ℙ¹) → Ω̄` is
  `gmEndPoint κ e ≫ (gmOpen κ).ι ≫ affineChart`. Both are the restriction to the local ring at
  `endProjectivePoint κ e`; there the ring map is `Ω̄ ← endField ← endRing ← 𝒪_{ℙ¹,e}`, whose point
  is the punctured end trait followed by `endTraitToProjectiveLine` (`Scheme.Spec_stalkClosedPointTo_fromSpecStalk`),
  which is the geometric end point by `EndPointCharts`.
