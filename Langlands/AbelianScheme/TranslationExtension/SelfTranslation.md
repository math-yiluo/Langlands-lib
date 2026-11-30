# Translations of a model with the translation extension property by its own points

The module `Langlands.AbelianScheme.TranslationExtension.SelfTranslation` applies the
translation extension property with `Z = X`. Throughout, `R` is a discrete valuation ring
with fraction field `K`, `B` an abelian variety over `K`, `X` a scheme over `Spec R` and
`e : B.X ≅ X_K` an isomorphism over `Spec K` from `B` to the generic fibre of `X`.

## Points of `B`

`bpt e k q hq` is the point `kpt X k q hq ≫ e.inv : Over.mk k ⟶ B.X` of `B` corresponding to
a point `q : S ⟶ X` over `k : S ⟶ Spec K` (see
`Langlands.AbelianScheme.TranslationExtension.Basic`). `eq_of_bpt_eq` shows that `q` is
determined by `bpt e k q hq`; `bpt_congr` and `bpt_comp` compute it.

## Self-translation data

For a binary operation `op` on the points of `B` over `Spec K`, the structure
`SelfTranslation e op` consists of an open subscheme `V` of `X ×_R X` and a morphism
`t : V ⟶ X` over `Spec R` (with `V` over `Spec R` through the first projection) such that
`V` contains the generic fibre and meets every irreducible component of the closed fibre,
`Φ = (pr₁, t) : V ⟶ X ×_R X` is flat, and `bpt (t(x, y)) = op (bpt x) (bpt y)` on points
over `Spec K`. These are the clauses of `Langlands.AbelianScheme.TranslationExtensionProperty`
for `Z = X`.

- `exists_selfTranslation`: if `X` is smooth over `Spec R` and has the translation
  extension property, then for every endomorphism `a` of `B.X` there is self-translation
  data for `op x y = (x ≫ a) · y`. It is the translation extension property for `Z = X` and
  the morphism `e.inv ≫ a : X_K ⟶ B`.
- `SelfTranslation.Φ` is `(x, y) ↦ (x, t(x, y))`, with `Φ_fst`, `Φ_snd`, `Φ_pT`;
  `gen_of_eq` restates the generic formula.
- `mem_V_of_isGood` and `isGood_Φ`: `V` contains every good point of `X ×_R X` (in the
  sense of `Langlands.AbelianScheme.TranslationExtension.Fibres`, for the structure
  morphism through the first projection), and `Φ` maps good points to good points, since
  it is flat.

## Inverse translations

- `SelfTranslation.restrict_comp_eq`: for self-translation data `L₁` for `op₁` and `L₂`
  for `op₂` with `op₂ x (op₁ x y) = y`, and `X` smooth and separated over `Spec R`, the
  composite `L₂.Φ ∘ L₁.Φ` is the inclusion on `L₁.Φ⁻¹(L₂.V)`. Both morphisms agree on
  points over `Spec K` by the generic formulas, so they agree by `ext_of_generic`
  (the source is flat over `Spec R` because it is an open subscheme of `X ×_R X`).
- `SelfTranslation.exists_Φ_eq_of_isGood`: if moreover `op₁ x (op₂ x y) = y`, every good
  point `x` of `X ×_R X` is `L₁.Φ y` for a point `y` of `L₁.V` lying over a good point:
  take `y = L₂.Φ x`.
