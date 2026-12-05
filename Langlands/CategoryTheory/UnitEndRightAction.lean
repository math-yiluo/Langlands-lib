import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Shift.CommShift
import Mathlib.Algebra.Group.Int.Defs

/-!
# The right action of endomorphisms of the unit

In a monoidal category `D`, an endomorphism `s : 𝟙_ D ⟶ 𝟙_ D` acts on every object `X` by the
right-unit conjugate `(ρ_ X).inv ≫ X ◁ s ≫ (ρ_ X).hom`. This action commutes with all morphisms
(naturality of the right unitor and the interchange law), it is `s` itself on the unit, and, when
`D` has a shift for which `- ⊗ 𝟙_ D` commutes with the shifts compatibly with the right unitor
of the unit and naturally in the second variable, its value on `(𝟙_ D)⟦m⟧` is `s⟦m⟧'`.
Consequently, if `s` is conjugate to `σ` along an isomorphism `B ≅ 𝟙_ D`, it acts on every
object receiving a map from an object `X ≅ B⟦m⟧` compatibly with the conjugate `τ` of `σ⟦m⟧'`.
-/

universe v u

open CategoryTheory MonoidalCategory Category

namespace Langlands.CategoryTheory

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- The right action of an endomorphism `s` of the unit commutes with every morphism. -/
@[reassoc]
theorem rightUnitor_whiskerLeft_conj_naturality (s : 𝟙_ D ⟶ 𝟙_ D) {X Y : D} (v : X ⟶ Y) :
    v ≫ (ρ_ Y).inv ≫ Y ◁ s ≫ (ρ_ Y).hom = ((ρ_ X).inv ≫ X ◁ s ≫ (ρ_ X).hom) ≫ v := by
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
  simp only [assoc]

/-- On the unit, `𝟙_ D ◁ s` is `s` conjugated by the right unitor. -/
theorem unit_whiskerLeft_comp_rightUnitor (s : 𝟙_ D ⟶ 𝟙_ D) :
    𝟙_ D ◁ s ≫ (ρ_ (𝟙_ D)).hom = (ρ_ (𝟙_ D)).hom ≫ s := by
  rw [← unitors_equal, leftUnitor_naturality]

/-- The right action of an endomorphism `s` of the unit on the unit is `s`. -/
theorem rightUnitor_whiskerLeft_conj_unit (s : 𝟙_ D ⟶ 𝟙_ D) :
    (ρ_ (𝟙_ D)).inv ≫ 𝟙_ D ◁ s ≫ (ρ_ (𝟙_ D)).hom = s := by
  rw [unit_whiskerLeft_comp_rightUnitor, Iso.inv_hom_id_assoc]

/-- The right action of `s` transported along an isomorphism. -/
theorem rightUnitor_whiskerLeft_conj_iso (s : 𝟙_ D ⟶ 𝟙_ D) {X Y : D} (e : X ≅ Y) :
    (ρ_ X).inv ≫ X ◁ s ≫ (ρ_ X).hom =
      e.hom ≫ ((ρ_ Y).inv ≫ Y ◁ s ≫ (ρ_ Y).hom) ≫ e.inv := by
  simp only [assoc]
  rw [rightUnitor_whiskerLeft_conj_naturality_assoc s e.hom]
  simp only [Iso.hom_inv_id, comp_id]

section Shift

variable [HasShift D ℤ]

/-- If `- ⊗ 𝟙_ D` commutes with the shift by `m` compatibly with the right unitor of the unit,
naturally in the second variable along `s`, then the right action of `s` on `(𝟙_ D)⟦m⟧` is
`s⟦m⟧'`. -/
theorem rightUnitor_whiskerLeft_conj_shift_unit (s : 𝟙_ D ⟶ 𝟙_ D) (m : ℤ)
    [iT : ((curriedTensor D).flip.obj (𝟙_ D)).CommShift ℤ]
    [iS : NatTrans.CommShift ((curriedTensor D).flip.map s) ℤ]
    (h : (((curriedTensor D).flip.obj (𝟙_ D)).commShiftIso m).hom.app (𝟙_ D) ≫
      (ρ_ (𝟙_ D)).hom⟦m⟧' = (ρ_ ((𝟙_ D)⟦m⟧)).hom) :
    (ρ_ ((𝟙_ D)⟦m⟧)).inv ≫ (𝟙_ D)⟦m⟧ ◁ s ≫ (ρ_ ((𝟙_ D)⟦m⟧)).hom = s⟦m⟧' := by
  have hc : (((curriedTensor D).flip.obj (𝟙_ D)).commShiftIso m).hom.app (𝟙_ D) ≫
      (𝟙_ D ◁ s)⟦m⟧' =
        (𝟙_ D)⟦m⟧ ◁ s ≫
          (((curriedTensor D).flip.obj (𝟙_ D)).commShiftIso m).hom.app (𝟙_ D) :=
    NatTrans.shift_app_comm ((curriedTensor D).flip.map s) m (𝟙_ D)
  rw [Iso.inv_comp_eq, ← h, ← reassoc_of% hc, ← Functor.map_comp,
    unit_whiskerLeft_comp_rightUnitor, Functor.map_comp, assoc]

/-- **The right action of an endomorphism of the unit on shifted copies of the unit.** Let `s`
be conjugate to `σ : B ⟶ B` along `φ : B ≅ 𝟙_ D`, and let `τ : X ⟶ X` be conjugate to `σ⟦m⟧'`
along `κ : X ≅ B⟦m⟧`. Under the hypotheses of `rightUnitor_whiskerLeft_conj_shift_unit`, every
`v : X ⟶ Y` satisfies `v ≫ (action of s on Y) = τ ≫ v`. -/
theorem comp_rightUnitor_whiskerLeft_conj_of_shift (s : 𝟙_ D ⟶ 𝟙_ D) (m : ℤ)
    [iT : ((curriedTensor D).flip.obj (𝟙_ D)).CommShift ℤ]
    [iS : NatTrans.CommShift ((curriedTensor D).flip.map s) ℤ]
    (h : (((curriedTensor D).flip.obj (𝟙_ D)).commShiftIso m).hom.app (𝟙_ D) ≫
      (ρ_ (𝟙_ D)).hom⟦m⟧' = (ρ_ ((𝟙_ D)⟦m⟧)).hom)
    {B : D} (φ : B ≅ 𝟙_ D) (σ : B ⟶ B) (hσ : φ.hom ≫ s = σ ≫ φ.hom)
    {X : D} (κ : X ≅ B⟦m⟧) (τ : X ⟶ X) (hτ : κ.hom ≫ σ⟦m⟧' = τ ≫ κ.hom)
    {Y : D} (v : X ⟶ Y) :
    v ≫ (ρ_ Y).inv ≫ Y ◁ s ≫ (ρ_ Y).hom = τ ≫ v := by
  have hB : (ρ_ (B⟦m⟧)).inv ≫ B⟦m⟧ ◁ s ≫ (ρ_ (B⟦m⟧)).hom = σ⟦m⟧' := by
    have hσ' : φ.hom ≫ s ≫ φ.inv = σ := by
      rw [reassoc_of% hσ, Iso.hom_inv_id, comp_id]
    rw [rightUnitor_whiskerLeft_conj_iso s ((shiftFunctor D m).mapIso φ),
      rightUnitor_whiskerLeft_conj_shift_unit s m h, ← hσ']
    simp only [Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp]
  have hX : (ρ_ X).inv ≫ X ◁ s ≫ (ρ_ X).hom = τ := by
    rw [rightUnitor_whiskerLeft_conj_iso s κ, hB, reassoc_of% hτ, Iso.hom_inv_id, comp_id]
  rw [rightUnitor_whiskerLeft_conj_naturality, hX]

end Shift

end Langlands.CategoryTheory
