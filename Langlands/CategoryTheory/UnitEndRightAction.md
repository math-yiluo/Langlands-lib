# The right action of endomorphisms of the unit

The module `Langlands.CategoryTheory.UnitEndRightAction` (namespace `Langlands.CategoryTheory`)
proves elementary facts about the action of an endomorphism `s : 𝟙_ D ⟶ 𝟙_ D` of the unit of a
monoidal category `D` on the objects of `D`. The action on `X` is the right-unit conjugate
```
X ≅ X ⊗ 𝟙 ⟶ X ⊗ 𝟙 ≅ X       ((ρ_ X).inv, then X ◁ s, then (ρ_ X).hom).
```

Source: standard facts about monoidal categories (the endomorphisms of the unit act naturally
on every object). The proofs use only the naturality of the right unitor, the interchange law
and `λ_ 𝟙 = ρ_ 𝟙` (Mathlib's `unitors_equal`). The shift statements follow from the definition
of a functor commuting with shifts (`Functor.CommShift`) and of a natural transformation
commuting with shifts (`NatTrans.CommShift`, `NatTrans.shift_app_comm`).

## Declarations

In a monoidal category `D`, for `s : 𝟙_ D ⟶ 𝟙_ D`:

- `rightUnitor_whiskerLeft_conj_naturality s v` (with a `@[reassoc]` variant): for every
  `v : X ⟶ Y`, `v` followed by the action of `s` on `Y` equals the action of `s` on `X`
  followed by `v`.
- `unit_whiskerLeft_comp_rightUnitor s`: `𝟙_ D ◁ s ≫ (ρ_ 𝟙).hom = (ρ_ 𝟙).hom ≫ s`.
- `rightUnitor_whiskerLeft_conj_unit s`: the action of `s` on `𝟙_ D` is `s`.
- `rightUnitor_whiskerLeft_conj_iso s e`: for `e : X ≅ Y`, the action of `s` on `X` is
  `e.hom`, then the action on `Y`, then `e.inv`.

Assume further that `D` has a shift by `ℤ`, that the functor `- ⊗ 𝟙_ D`
(`(curriedTensor D).flip.obj (𝟙_ D)`) commutes with the shifts, and that the natural
transformation `- ◁ s` (`(curriedTensor D).flip.map s`) commutes with the shifts. Let `m : ℤ`
and let `h` be the compatibility of the right unitor of `𝟙` with the shift by `m`:
```
(commShiftIso m).hom.app 𝟙 ≫ (ρ_ 𝟙).hom⟦m⟧' = (ρ_ (𝟙⟦m⟧)).hom.
```

- `rightUnitor_whiskerLeft_conj_shift_unit s m h`: the action of `s` on `(𝟙_ D)⟦m⟧` is `s⟦m⟧'`.
- `comp_rightUnitor_whiskerLeft_conj_of_shift s m h φ σ hσ κ τ hτ v`: let `φ : B ≅ 𝟙_ D` and
  `σ : B ⟶ B` with `φ.hom ≫ s = σ ≫ φ.hom`. Let `κ : X ≅ B⟦m⟧` and `τ : X ⟶ X` with
  `κ.hom ≫ σ⟦m⟧' = τ ≫ κ.hom`. Then every `v : X ⟶ Y` satisfies
  `v ≫ (ρ_ Y).inv ≫ Y ◁ s ≫ (ρ_ Y).hom = τ ≫ v`.

The two instance arguments of the shift statements are named `iT` (for `- ⊗ 𝟙_ D`) and `iS`
(for `- ◁ s`). A caller can then supply them explicitly when instance search would find
different but definitionally equal instances.

## Proofs

- Naturality: `rightUnitor_inv_naturality`, then the interchange law
  `v ▷ 𝟙 ≫ Y ◁ s = X ◁ s ≫ v ▷ 𝟙` (`whisker_exchange`), then `rightUnitor_naturality`.
- On the unit: `(ρ_ 𝟙).hom = (λ_ 𝟙).hom` and the naturality of the left unitor give
  `𝟙 ◁ s ≫ (ρ_ 𝟙).hom = (ρ_ 𝟙).hom ≫ s`.
- On `𝟙⟦m⟧`: `NatTrans.shift_app_comm` for `- ◁ s` at `𝟙` gives
  `(commShiftIso m).hom.app 𝟙 ≫ (𝟙 ◁ s)⟦m⟧' = 𝟙⟦m⟧ ◁ s ≫ (commShiftIso m).hom.app 𝟙`.
  Rewrite `(ρ_ (𝟙⟦m⟧)).hom` on both sides of the claim
  `𝟙⟦m⟧ ◁ s ≫ (ρ_ (𝟙⟦m⟧)).hom = (ρ_ (𝟙⟦m⟧)).hom ≫ s⟦m⟧'` using `h`. The claim then follows from
  this identity and the image under `⟦m⟧` of the identity on the unit.
- The last statement combines the previous ones. The action of `s` on `B⟦m⟧` is `σ⟦m⟧'`, by
  transport along `φ⟦m⟧` and the shift statement. Hence its action on `X` is `τ`, by transport
  along `κ`. Naturality then applies to `v`.
