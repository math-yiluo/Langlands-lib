import Langlands.GroupScheme.Loop.ConjugateAction
import Langlands.GroupScheme.Loop.TautologicalLie
import Langlands.GroupScheme.OrbitGerbe

/-! # Conjugacy of represented stabilizers -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop.Conjugates

open FppfTorsor

variable {S : Scheme.{u}} {G J H : GroupScheme S} {V : Over S} [ModObj G.X V]
  {θ : J ⟶ G} {φ : H ⟶ G} {x y : 𝟙_ _ ⟶ V} {r : 𝟙_ _ ⟶ G.X}
  (hx : IsOrbitStabilizer θ x) (hy : IsOrbitStabilizer φ y)
  (hr : r • x = y)

private theorem exists_point {W : Over S} (j : W ⟶ J.X)
    (hx : IsOrbitStabilizer θ x) (hy : IsOrbitStabilizer φ y) (hr : r • x = y) :
    ∃ h : W ⟶ H.X, h ≫ φ.hom.hom = (toUnit W ≫ r) * (j ≫ θ.hom.hom) * (toUnit W ≫ r)⁻¹ := by
  apply (hy.2 _).mp
  have h := (hx.2 (j ≫ θ.hom.hom)).mpr ⟨j, rfl⟩
  rw [← hr, ModObj.comp_smul, mul_smul, inv_smul_smul, mul_smul, h]

private def mapPoint {W : Over S} (j : W ⟶ J.X) : W ⟶ H.X :=
  (exists_point j hx hy hr).choose

private theorem mapPoint_spec {W : Over S} (j : W ⟶ J.X) :
    mapPoint hx hy hr j ≫ φ.hom.hom =
      (toUnit W ≫ r) * (j ≫ θ.hom.hom) * (toUnit W ≫ r)⁻¹ :=
  (exists_point j hx hy hr).choose_spec

private theorem reverse_smul (hr : r • x = y) : r⁻¹ • y = x := by
  rw [← hr, inv_smul_smul]

private theorem inverse_point {W : Over S} (j : W ⟶ J.X) :
    mapPoint hy hx (reverse_smul hr) (mapPoint hx hy hr j) = j := by
  have := hx.1
  apply (cancel_mono θ.hom.hom).mp
  rw [mapPoint_spec, mapPoint_spec, GrpObj.comp_inv, inv_inv,
    ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right]

private def pointIso (W : Over S) : (W ⟶ J.X) ≃* (W ⟶ H.X) where
  toFun := mapPoint hx hy hr
  invFun := mapPoint hy hx (reverse_smul hr)
  left_inv := inverse_point hx hy hr
  right_inv h := by
    have hh := inverse_point hy hx (reverse_smul hr) h
    simpa only [inv_inv] using hh
  map_mul' j j' := by
    have := hy.1
    apply (cancel_mono φ.hom.hom).mp
    rw [MonObj.mul_comp, mapPoint_spec, mapPoint_spec, mapPoint_spec, MonObj.mul_comp]
    simp only [mul_assoc, inv_mul_cancel_left]

private theorem pointIso_natural {W U : Over S} (f : U ⟶ W) (j : W ⟶ J.X) :
    pointIso hx hy hr U (f ≫ j) = f ≫ pointIso hx hy hr W j := by
  have := hy.1
  apply (cancel_mono φ.hom.hom).mp
  change mapPoint hx hy hr (f ≫ j) ≫ φ.hom.hom = (f ≫ mapPoint hx hy hr j) ≫ φ.hom.hom
  rw [Category.assoc, mapPoint_spec, mapPoint_spec, Category.assoc, MonObj.comp_mul,
    MonObj.comp_mul, GrpObj.comp_inv, comp_toUnit_assoc]

/-- Conjugation restricted to the two represented stabilizers. -/
def stabilizerIso : J ≅ H :=
  isoOfPoints (pointIso hx hy hr) (pointIso_natural hx hy hr)

theorem stabilizerIso_spec : Conjugates θ φ (stabilizerIso hx hy hr) r := by
  intro W j
  rw [← Category.assoc, stabilizerIso, comp_isoOfPoints_hom]
  change _ = (mapPoint hx hy hr j ≫ φ.hom.hom) * _
  rw [mapPoint_spec, inv_mul_cancel_right]

open Langlands.GroupScheme.Lie

private theorem fixes_lie (C : LieChart G V) (j : relativeKernel H (𝟙_ _))
    (hj : j.val ≫ φ.hom.hom = (C.points _ y).val)
    {W : Over S} (g : W ⟶ G.X)
    (hc : ∀ {U : Over S} (t : U ⟶ W) (h : U ⟶ H.X),
      (t ≫ g) * (h ≫ φ.hom.hom) = (h ≫ φ.hom.hom) * (t ≫ g)) :
    g • (toUnit W ≫ y) = toUnit W ≫ y := by
  apply (C.points W).injective
  apply Subtype.ext
  rw [C.adjoint, C.naturality, ← hj, ← Category.assoc, hc, mul_inv_cancel_right]

private theorem commute_image [IsCommMonObj H.X] {W : Over S} (a b : W ⟶ H.X) :
    (a ≫ φ.hom.hom) * (b ≫ φ.hom.hom) = (b ≫ φ.hom.hom) * (a ≫ φ.hom.hom) := by
  rw [← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm]

include hx hr in
private theorem commute_stabilizer [IsCommMonObj J.X] {W : Over S} (a b : W ⟶ G.X)
    (ha : a • (toUnit W ≫ y) = toUnit W ≫ y)
    (hb : b • (toUnit W ≫ y) = toUnit W ≫ y) : a * b = b * a := by
  let g := toUnit W ≫ r
  have h : ∀ c : W ⟶ G.X, c • (toUnit W ≫ y) = toUnit W ≫ y →
      ∃ j : W ⟶ J.X, j ≫ θ.hom.hom = g⁻¹ * c * g := by
    intro c hc
    apply (hx.2 _).mp
    rw [← hr, ModObj.comp_smul] at hc
    rw [mul_smul, mul_smul, hc, inv_smul_smul]
  obtain ⟨i, hi⟩ := h a ha
  obtain ⟨j, hj⟩ := h b hb
  have he := commute_image (φ := θ) i j
  rw [hi, hj] at he
  simp only [mul_assoc, mul_inv_cancel_left, mul_left_cancel_iff] at he
  rw [← mul_assoc, ← mul_assoc] at he
  exact mul_right_cancel he

variable {V' : Over S} [ModObj G.X V'] {z : 𝟙_ _ ⟶ V'}
  [IsCommMonObj J.X] [IsCommMonObj H.X]
  (C : LieChart G V) {D : LieChart G V'} (hd : D.SelfCentralizing)
  (hz : IsOrbitStabilizer φ z) (j : relativeKernel H (𝟙_ _))
  (hj : j.val ≫ φ.hom.hom = (C.points _ y).val)

include hx hr hd hz hj in
/-- A vector conjugate to `x` and lying in the Lie algebra of the stabilizer
of `z` has that same stabilizer, when both stabilizers are commutative. -/
theorem stabilizer_of_lie : IsOrbitStabilizer φ y := by
  have fixes : ∀ {W : Over S} (h : W ⟶ H.X),
      (h ≫ φ.hom.hom) • (toUnit W ≫ y) = toUnit W ≫ y := by
    intro W h
    apply fixes_lie C j hj
    intro U t a
    rw [← Category.assoc]
    exact commute_image _ _
  refine ⟨hz.1, ?_⟩
  intro W g
  constructor
  · intro hg
    apply (hz.2 _).mp
    obtain ⟨l, hl⟩ := LieChart.SelfCentralizing.lift hd hz
    apply fixes_lie D l hl
    intro U t h
    apply commute_stabilizer hx hr _ _ _ (fixes h)
    have he := congrArg (fun f => t ≫ f) hg
    rw [ModObj.comp_smul, comp_toUnit_assoc] at he
    exact he
  · rintro ⟨h, rfl⟩
    exact fixes h

end Langlands.GroupScheme.Loop.Conjugates
