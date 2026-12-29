import Langlands.Ngo.Hitchin.SheetRotation

/-! # Rotation of sheet values and equivariance of the fixed torus -/

noncomputable section
universe u v w d e
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Multiplicative
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin
open MarkedModification

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

/-- Evaluating a character after a matrix of powers amounts to composing
the corresponding linear form with the endomorphism of cocharacters. -/
private theorem matrix_character {I : Type w} [Fintype I] {N : Type e} [AddCommGroup N]
    (b : Module.Basis I ℤ N) (T : Module.End ℤ N) (x : N →ₗ[ℤ] ℤ)
    {P : Type u} [CommGroup P] (v : I → P) :
    ∏ i, (∏ j, v j ^ b.repr (T (b j)) i) ^ x (b i) = ∏ j, v j ^ x (T (b j)) := by
  simp only [← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  have he : x (T (b j)) = ∑ i, b.repr (T (b j)) i * x (b i) := by
    conv_lhs => rw [← b.sum_repr (T (b j))]
    simp only [map_sum, map_zsmul, zsmul_eq_mul, Int.cast_id]
  rw [he]
  generalize (Finset.univ : Finset I) = s
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]

/-- Rotation follows from the inverse in the definition of the deck sheet.
For a fixed point the matrix of translation acts dually on the character.
On a cocharacter column the sum of translates evaluates to the product norm. -/
theorem sheetRotation : SheetRotationStatement.{u,v,w,d,e} := by
  intro Y Z p J K G _ _ I _ L M N _ _ E τ D b R ρ U V l f β h s hf hl hs
  let a := fun (y : V ⟶ J.X) (g : G) =>
    E.sheetValue (deckSheet τ (V := U) (l := l.left) (Over.w l) g) (f ≫ y)
  let σ := Units.map β.left.appTop.hom.toMonoidHom
  let α := E.inducedAction τ D b ρ
  let ev := E.sheetCharacter D b R l
  have ha (y : V ⟶ J.X) (g : G) : a y (h * g) = σ (a y g) := by
    have hβ : β.left ≫ l.left = l.left ≫ (τ h⁻¹).asIso.hom.left := congrArg Over.Hom.left hl
    have he := E.deckValue_restrict τ (V := U) (l := l.left) (Over.w l) β g (f ≫ y)
    rw [← Category.assoc β f y, hf] at he
    have hsh : deckSheet τ (V := U) (l := β.left ≫ l.left)
        (Over.w (β ≫ l)) g =
        deckSheet τ (V := U) (l := l.left) (Over.w l) (h * g) := by
      apply pullback.hom_ext
      · rw [deckSheet_fst, deckSheet_fst]
      · rw [deckSheet_snd, deckSheet_snd, hβ, Category.assoc, mul_inv_rev, map_mul,
          Aut.mul_asIso, Iso.trans_hom, Over.comp_left]
    rw [hsh] at he
    exact he
  refine ⟨ha, ?_, ?_⟩
  · intro z hz x
    let y := fun i => z ≫ (CommGroupScheme.groupHom (D.proj i)).hom.hom
    let v := fun i => σ (a (y i) 1)
    have hfix (i) : a (y i) 1 = ∏ j, v j ^ (b.repr (ρ h (b j)) i) := by
      have h₀ := E.sheetValue_inducedAction τ D b ρ (V := U) (l := l.left) (Over.w l) (f ≫ z) h i
      rw [Category.assoc f z, hz h] at h₀
      have hv (j) : v j = a (y j) h := by simpa only [mul_one] using (ha (y j) 1).symm
      simp only [hv, a, y, deckSheet_one, ← Category.assoc]
      exact h₀
    have he (m : M) : ev (f ≫ z) (ofAdd m) = ∏ i, a (y i) 1 ^ R.toPerfPair m (b i) := by
      simp only [a, y, deckSheet_one, ← Category.assoc]
      rfl
    change ev (f ≫ z) (ofAdd (s x)) = σ (ev (f ≫ z) (ofAdd x))
    rw [he, he, map_prod]
    simp only [map_zpow]
    calc
      _ = ∏ i, (∏ j, v j ^ b.repr (ρ h (b j)) i) ^ R.toPerfPair (s x) (b i) :=
        Finset.prod_congr rfl fun i _ => congrArg (· ^ R.toPerfPair (s x) (b i)) (hfix i)
      _ = ∏ j, v j ^ R.toPerfPair (s x) (ρ h (b j)) := matrix_character b _ _ v
      _ = _ := Finset.prod_congr rfl fun j _ => congrArg (v j ^ ·) (hs x (b j))
  · intro y n x
    have he (w : U ⟶ K.X) : ev (w ≫ (CommGroupScheme.groupHom (∑ g, (α g).asHom)).hom.hom) =
        E.deckNorm τ (V := U) (l := l.left) (Over.w l) D b R ρ w := by
      apply dualBasis_hom_ext R b
      intro i
      rw [show ev = E.sheetCharacter D b R l from rfl, UnitRestriction.sheetCharacter,
        MonoidHom.mk'_apply, dualBasisHom_coord]
      exact E.sheet_sum_action τ D b R ρ (Over.w l) w i
    rw [comp_groupHom_comp, he, UnitRestriction.deckNorm_column]

end Langlands.Ngo.Hitchin
