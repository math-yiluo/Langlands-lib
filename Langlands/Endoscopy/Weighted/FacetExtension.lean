import Langlands.Endoscopy.Weighted.FacetRechart

/-! # Rational moves in a subsystem and full fixers -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R S U : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "Ω" => SeparableClosure F

namespace Chart

variable {C : Chart R P}
  {v w z : ToralPoint D ℚ} {n n' : rationalPoints C.G}

private theorem move_height (a b : rationalPoints C.G) (χ : rationalCharacters C.G) :
    valuationHeight C.G (a * b) χ = valuationHeight C.G a χ + valuationHeight C.G b χ := by
  unfold valuationHeight
  rw [map_mul, toAdd_mul, AddMonoidHom.comp_add, neg_add, AddMonoidHom.add_apply]

private theorem cancel_ord {a : WithTop ℝ} {b c e u : ℝ} (h : a + b = (c : WithTop ℝ)) :
    a + ↑(e + b) = (u : WithTop ℝ) ↔ e = u - c := by
  rw [add_comm e, WithTop.coe_add, ← add_assoc, h, ← WithTop.coe_add, WithTop.coe_eq_coe,
      add_comm, eq_sub_iff_add_eq]

theorem CarriesTo.left_iff {g₀ : GeometricLie.Points (SeparableClosure F) C.G}
    (h : C.CarriesTo g₀ v w n) (m : rationalPoints C.G) :
    C.CarriesTo g₀ v z (m * n) ↔ (C.rechart g₀).Carries w z m := by
  have H (χ : rationalCharacters C.G) := cancel_ord (e := valuationHeight C.G m χ)
    (u := (((z - v) (LeviHeight.restrict C.p C.L χ) : ℚ) : ℝ)) (h.height χ)
  simp only [← Rat.cast_sub, ← LinearMap.sub_apply, sub_sub_sub_cancel_right] at H
  constructor
  · intro a
    constructor
    · intro χ
      apply (H χ).mp
      rw [← move_height]
      exact a.height χ
    · intro d Y
      let liftPt : rationalPoints C.G →* GeometricLie.Points Ω C.G :=
        (Lie.affineMap C.G (Algebra.ofId F Ω)).comp (AffineWeil.sectionsCoeffEquiv F C.G).toMonoidHom
      let X := adjoint C.G Ω (liftPt n⁻¹) Y
      have e : adjoint C.G Ω (liftPt n) X = Y := by
        unfold X
        rw [← Module.End.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
        rfl
      have b := (a.bounds d X).trans (h.bounds d X).symm
      rw [map_mul, map_mul, map_mul, Module.End.mul_apply] at b
      change (C.rechart g₀).splitBound z d (adjoint C.G Ω (liftPt m)
        (adjoint C.G Ω (liftPt n) X)) ↔ (C.rechart g₀).splitBound w d (adjoint C.G Ω (liftPt n) X) at b
      rw [e] at b
      exact b
  · intro a
    constructor
    · intro χ
      rw [move_height]
      exact (H χ).mpr (a.height χ)
    · intro d X
      rw [map_mul, map_mul, map_mul, Module.End.mul_apply]
      exact (a.bounds d _).trans (h.bounds d X)

theorem CarriesTo.right_iff {g₀ : GeometricLie.Points (SeparableClosure F) C.G}
    (h : C.CarriesTo g₀ v w n) (m : rationalPoints C.G) :
    C.CarriesTo g₀ v w (n * m) ↔ C.Fixes v m := by
  rw [← carries_self_iff]
  have H (χ : rationalCharacters C.G) := cancel_ord (e := valuationHeight C.G m χ)
    (u := (((w - v) (LeviHeight.restrict C.p C.L χ) : ℚ) : ℝ)) (h.height χ)
  simp only [sub_self] at H
  constructor
  · intro a
    constructor
    · intro χ
      rw [sub_self, LinearMap.zero_apply, Rat.cast_zero]
      apply (H χ).mp
      rw [add_comm (valuationHeight C.G m χ), ← move_height]
      exact a.height χ
    · intro d X
      have b := a.bounds d X
      rw [map_mul, map_mul, map_mul, Module.End.mul_apply] at b
      exact (h.bounds d _).symm.trans b
  · intro a
    constructor
    · intro χ
      rw [move_height, add_comm (valuationHeight C.G n χ)]
      exact (H χ).mpr (by simpa using a.height χ)
    · intro d X
      rw [map_mul, map_mul, map_mul, Module.End.mul_apply]
      exact (h.bounds d _).trans (a.bounds d X)

theorem CarriesTo.fixes_iff {g₀ : GeometricLie.Points (SeparableClosure F) C.G}
    (h : C.CarriesTo g₀ v w n) (h' : C.CarriesTo g₀ v z n')
    (m : rationalPoints C.G) :
    C.Fixes v (n'⁻¹ * m * n) ↔ (C.rechart g₀).Carries w z m := by
  rw [← h'.right_iff, ← h.left_iff, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]

end Chart

/-- A rational element of a full-rank subsystem moves between two rational
ambient positions exactly when it does so in the subsystem. -/
def FacetExtensionStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R S U : Set D.I} {k : Type r} [Field k] [Finite k]
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {M : Chart S P} (W : Words U) (t : Transport R k),
    C.NormalizedBy W → C.Realizes t →
  ∀ (h : S ⊆ R) (i : M.G ⟶ C.G), C.Restricts M h i →
  ∀ (v w : ToralPoint D ℚ), t.Position v → t.Position w →
  ∀ m : rationalPoints M.G, C.Carries v w (rationalPoints.map i m) ↔ M.Carries v w m

end Langlands.Endoscopy.Weighted.Facet
