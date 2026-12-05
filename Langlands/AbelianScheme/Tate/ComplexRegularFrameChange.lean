import Langlands.AbelianScheme.Tate.ComplexRegularWeilFrames

/-! # Changes of regular period frames -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme.ComplexExponentialSystem

open Global Langlands.Shimura.PEL

local notation "Af" => FiniteAdeles ℚ
local notation "P" => (fun _ : ℕ => True)

section MulRight

variable (u : ComplexExponentialSystem) {X : AbelianScheme ComplexBase}
  {D : Type} [Ring D] [Algebra ℚ D] (i : D →ₐ[ℚ] Rationalization.End X)
  (h : RationalProfiniteIntegerAdeleComparison)

set_option quotPrecheck false in
local notation "QH" => (ℚ ⊗[ℤ] (u.obj X).periodLattice)

/-- Precomposition of a regular period frame with right multiplication by a
unit of the algebra. -/
def regularFrameMulRight (f : u.RegularPeriodFrame i) (g : Dˣ) : u.RegularPeriodFrame i := by
  letI := u.periodModule i
  exact (g.mulRightLinearEquiv D).trans f

theorem regularFrameMulRight_apply (f : u.RegularPeriodFrame i) (g : Dˣ) (a : D) :
    letI := u.periodModule i
    u.regularFrameMulRight i f g a = f (a * (g : D)) := rfl

/-- Every regular period frame is obtained from a given one by right
multiplication by a unit. -/
theorem exists_eq_regularFrameMulRight (f f' : u.RegularPeriodFrame i) :
    ∃ g : Dˣ, f' = u.regularFrameMulRight i f g := by
  let := u.periodModule i
  let g : D := f.symm (f' 1)
  let g' : D := f'.symm (f 1)
  have hf' (a : D) : f' a = f (a * g) := by
    have h1 := f'.map_smul a 1
    rw [smul_eq_mul, mul_one] at h1
    rw [h1, show f' 1 = f g from (f.apply_symm_apply _).symm, ← f.map_smul, smul_eq_mul]
  have h1 : g' * g = 1 := by
    apply f.injective
    rw [← hf', LinearEquiv.apply_symm_apply]
  have h2 : g * g' = 1 := by
    apply f'.injective
    rw [hf' (g * g'), hf' 1, mul_assoc, h1, mul_one, one_mul]
  exact ⟨⟨g, g', h2, h1⟩, LinearEquiv.ext fun a => hf' a⟩

/-- The real realization of the changed frame. -/
theorem realRegularPeriodEquiv_mulRight (f : u.RegularPeriodFrame i) (g : Dˣ)
    (x : ℝ ⊗[ℚ] D) :
    u.realRegularPeriodEquiv i (u.regularFrameMulRight i f g) x =
      u.realRegularPeriodEquiv i f (x * (regularUnitDiagonal ℝ g : ℝ ⊗[ℚ] D)) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, hx, hy, add_mul, map_add]
  | tmul r a =>
    change _ = u.realRegularPeriodEquiv i f ((r ⊗ₜ[ℚ] a) * ((1 : ℝ) ⊗ₜ[ℚ] (g : D)))
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, realRegularPeriodEquiv_tmul,
      realRegularPeriodEquiv_tmul]
    rfl

/-- Changing the frame by a unit conjugates the realized complex structure. -/
theorem realRegularPeriodHom_mulRight (f : u.RegularPeriodFrame i) (g : Dˣ) (z : ℂ) :
    u.realRegularPeriodHom i (u.regularFrameMulRight i f g) z =
      (regularUnitDiagonal ℝ g : ℝ ⊗[ℚ] D) * u.realRegularPeriodHom i f z *
        (↑(regularUnitDiagonal ℝ g)⁻¹ : ℝ ⊗[ℚ] D) := by
  apply (u.realRegularPeriodEquiv i (u.regularFrameMulRight i f g)).injective
  have h1 := u.realRegularPeriodHom_apply i (u.regularFrameMulRight i f g) z 1
  rw [one_mul] at h1
  rw [h1, realRegularPeriodEquiv_mulRight, realRegularPeriodEquiv_mulRight, one_mul]
  simp only [mul_assoc, Units.inv_mul, mul_one]
  exact (u.realRegularPeriodHom_apply i f z _).symm

/-- The normalized form of the changed frame. -/
theorem normalizedRegularForm_mulRight (f : u.RegularPeriodFrame i) (g : Dˣ)
    (Ω : ComplexRiemannForm (u.obj X).periodLattice) (a b : D) :
    u.normalizedRegularForm i (u.regularFrameMulRight i f g) Ω a b =
      u.normalizedRegularForm i f Ω (a * (g : D)) (b * (g : D)) := rfl

/-- The finite-adelic frame of the changed frame. -/
theorem adelicRegularPeriodFrame_mulRight (f : u.RegularPeriodFrame i) (g : Dˣ)
    (x : Af ⊗[ℚ] D) :
    u.adelicRegularPeriodFrame i h (u.regularFrameMulRight i f g) x =
      u.adelicRegularPeriodFrame i h f (x * (regularUnitDiagonal Af g : Af ⊗[ℚ] D)) := by
  let := u.periodModule i
  let := u.periodModule_isScalarTower i
  rw [adelicRegularPeriodFrame_apply, adelicRegularPeriodFrame_apply]
  refine congrArg ((u.obj X).adelicRationalPeriodEquiv h) ?_
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, hx, hy, add_mul, map_add]
  | tmul r a =>
    change _ = LinearEquiv.baseChange ℚ Af D QH (f.restrictScalars ℚ)
      ((r ⊗ₜ[ℚ] a) * ((1 : Af) ⊗ₜ[ℚ] (g : D)))
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, LinearEquiv.baseChange_tmul,
      LinearEquiv.baseChange_tmul]
    rfl

variable (f : u.RegularPeriodFrame i)

/-- The frame unit is determined by the value of the Tate frame at one. -/
theorem periodFrameUnit_eq_of_apply_one
    (η : letI := scalarExtensionAlgebraModule D D Af
      Tate.AdelicFrame X h i (Af ⊗[ℚ] D) (𝟙 ComplexBase)) (w : (Af ⊗[ℚ] D)ˣ)
    (hw : η 1 = u.adelicRegularPeriodFrame i h f (w : Af ⊗[ℚ] D)) :
    u.periodFrameUnit i h f η = w := by
  let := scalarExtensionAlgebraModule D D Af
  have hs := u.periodFrameUnit_spec i h f η 1
  rw [one_mul, hw] at hs
  exact Units.ext ((u.adelicRegularPeriodFrame i h f).injective hs).symm

/-- Changing the regular frame by `g` multiplies the frame unit on the right
by the inverse of `g`. -/
theorem periodFrameUnit_mulRight (g : Dˣ)
    (η : letI := scalarExtensionAlgebraModule D D Af
      Tate.AdelicFrame X h i (Af ⊗[ℚ] D) (𝟙 ComplexBase)) :
    u.periodFrameUnit i h (u.regularFrameMulRight i f g) η =
      u.periodFrameUnit i h f η * (regularUnitDiagonal Af g)⁻¹ := by
  apply periodFrameUnit_eq_of_apply_one
  rw [adelicRegularPeriodFrame_mulRight, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
  simpa only [one_mul] using u.periodFrameUnit_spec i h f η 1

/-- Precomposing the Tate frame with right multiplication by `w` multiplies
the frame unit on the left by `w`. -/
theorem periodFrameUnit_of_mul_right
    (η η' : letI := scalarExtensionAlgebraModule D D Af
      Tate.AdelicFrame X h i (Af ⊗[ℚ] D) (𝟙 ComplexBase)) (w : (Af ⊗[ℚ] D)ˣ)
    (hw : ∀ x, η' x = η (x * (w : Af ⊗[ℚ] D))) :
    u.periodFrameUnit i h f η' = w * u.periodFrameUnit i h f η := by
  apply periodFrameUnit_eq_of_apply_one
  rw [hw, one_mul, u.periodFrameUnit_spec i h f η, Units.val_mul]

end MulRight

section Isogeny

variable (u : ComplexExponentialSystem) {X Y : AbelianScheme ComplexBase}
  {D : Type} [Ring D] [Algebra ℚ D]
  (iX : D →ₐ[ℚ] Rationalization.End X) (iY : D →ₐ[ℚ] Rationalization.End Y)
  (h : RationalProfiniteIntegerAdeleComparison)
  (e : Rationalization.of X ≅ Rationalization.of Y)
  (he : ∀ d, Rationalization.comp X X Y (iX d).asHom e.hom =
    Rationalization.comp X Y Y e.hom (iY d).asHom)

set_option quotPrecheck false in
local notation "QX" => (ℚ ⊗[ℤ] (u.obj X).periodLattice)
set_option quotPrecheck false in
local notation "QY" => (ℚ ⊗[ℤ] (u.obj Y).periodLattice)

theorem comp0_eq_comp {A B C : AbelianScheme ComplexBase} (f : Hom0 A B) (g : Hom0 B C) :
    comp0 A B C f g = Rationalization.comp A B C f g := rfl

include he in
/-- The rational period maps of an equivariant rational isomorphism
intertwine the two rational period actions. -/
theorem rationalPeriodMap_intertwine (d : D) (v : QX) :
    u.rationalPeriodMap e.hom (u.rationalPeriodMap (iX d).asHom v) =
      u.rationalPeriodMap (iY d).asHom (u.rationalPeriodMap e.hom v) := by
  rw [← LinearMap.comp_apply (u.rationalPeriodMap e.hom),
    ← LinearMap.comp_apply (u.rationalPeriodMap (iY d).asHom),
    ← rationalPeriodMap_comp, ← rationalPeriodMap_comp, comp0_eq_comp, comp0_eq_comp, he d]

theorem rationalPeriodMap_hom_inv (v : QX) :
    u.rationalPeriodMap e.inv (u.rationalPeriodMap e.hom v) = v := by
  rw [← LinearMap.comp_apply (u.rationalPeriodMap e.inv), ← rationalPeriodMap_comp,
    comp0_eq_comp]
  have h1 : Rationalization.comp X Y X e.hom e.inv = id0 X := e.hom_inv_id
  rw [h1, rationalPeriodMap_id, LinearMap.id_apply]

theorem rationalPeriodMap_inv_hom (v : QY) :
    u.rationalPeriodMap e.hom (u.rationalPeriodMap e.inv v) = v := by
  rw [← LinearMap.comp_apply (u.rationalPeriodMap e.hom), ← rationalPeriodMap_comp,
    comp0_eq_comp]
  have h1 : Rationalization.comp Y X Y e.inv e.hom = id0 Y := e.inv_hom_id
  rw [h1, rationalPeriodMap_id, LinearMap.id_apply]

include he in
/-- An equivariant rational isomorphism identifies the rational period
modules. -/
def periodModuleIso :
    letI := u.periodModule iX
    letI := u.periodModule iY
    QX ≃ₗ[D] QY :=
  letI := u.periodModule iX
  letI := u.periodModule iY
  { toFun := u.rationalPeriodMap e.hom
    invFun := u.rationalPeriodMap e.inv
    map_add' := map_add _
    map_smul' := fun d v => u.rationalPeriodMap_intertwine iX iY e he d v
    left_inv := fun v => u.rationalPeriodMap_hom_inv e v
    right_inv := fun v => u.rationalPeriodMap_inv_hom e v }

include he in
/-- The regular period frame transported along an equivariant rational
isomorphism. -/
def regularFrameMap (f : u.RegularPeriodFrame iX) : u.RegularPeriodFrame iY := by
  letI := u.periodModule iX
  letI := u.periodModule iY
  exact f.trans (u.periodModuleIso iX iY e he)

theorem regularFrameMap_apply (f : u.RegularPeriodFrame iX) (a : D) :
    letI := u.periodModule iX
    letI := u.periodModule iY
    u.regularFrameMap iX iY e he f a = u.rationalPeriodMap e.hom (f a) := rfl

/-- The real realization of the transported frame is the coordinate
differential of the isomorphism. -/
theorem realRegularPeriodEquiv_map (f : u.RegularPeriodFrame iX) (x : ℝ ⊗[ℚ] D) :
    u.realRegularPeriodEquiv iY (u.regularFrameMap iX iY e he f) x =
      u.rationalCoordinateDifferential e.hom (u.realRegularPeriodEquiv iX f x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]
  | tmul r a =>
    rw [realRegularPeriodEquiv_tmul, realRegularPeriodEquiv_tmul,
      LinearMap.map_smul_of_tower, rationalCoordinateDifferential_period]
    rfl

/-- The transported frame realizes the same complex structure. -/
theorem realRegularPeriodHom_map (f : u.RegularPeriodFrame iX) (z : ℂ) :
    u.realRegularPeriodHom iY (u.regularFrameMap iX iY e he f) z =
      u.realRegularPeriodHom iX f z := by
  apply (u.realRegularPeriodEquiv iY (u.regularFrameMap iX iY e he f)).injective
  have h1 := u.realRegularPeriodHom_apply iY (u.regularFrameMap iX iY e he f) z 1
  rw [one_mul] at h1
  rw [h1, realRegularPeriodEquiv_map, realRegularPeriodEquiv_map, ← map_smul,
    ← (u.realRegularPeriodHom_apply iX f z 1), one_mul]

/-- The finite-adelic frame of the transported frame is the finite-adelic
Tate map of the isomorphism after the original frame. -/
theorem adelicRegularPeriodFrame_map (f : u.RegularPeriodFrame iX) (x : Af ⊗[ℚ] D) :
    u.adelicRegularPeriodFrame iY h (u.regularFrameMap iX iY e he f) x =
      Tate.rationalHomMap complexTest P e.hom (u.adelicRegularPeriodFrame iX h f x) := by
  let := u.periodModule iX
  let := u.periodModule_isScalarTower iX
  let := u.periodModule iY
  let := u.periodModule_isScalarTower iY
  rw [adelicRegularPeriodFrame_apply, adelicRegularPeriodFrame_apply,
    adelicRationalPeriodEquiv_naturality]
  refine congrArg ((u.obj Y).adelicRationalPeriodEquiv h) ?_
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, hx, map_add, map_add, hy]
  | tmul r a =>
    rw [LinearEquiv.baseChange_tmul, LinearEquiv.baseChange_tmul, LinearMap.baseChange_tmul]
    rfl

/-- Transporting both the regular frame and the Tate frame along the
isomorphism leaves the frame unit unchanged. -/
theorem periodFrameUnit_map (f : u.RegularPeriodFrame iX)
    (η : letI := scalarExtensionAlgebraModule D D Af
      Tate.AdelicFrame X h iX (Af ⊗[ℚ] D) (𝟙 ComplexBase))
    (η' : letI := scalarExtensionAlgebraModule D D Af
      Tate.AdelicFrame Y h iY (Af ⊗[ℚ] D) (𝟙 ComplexBase))
    (hη : ∀ x, η' x = Tate.rationalHomMap complexTest P e.hom (η x)) :
    u.periodFrameUnit iY h (u.regularFrameMap iX iY e he f) η' =
      u.periodFrameUnit iX h f η := by
  apply periodFrameUnit_eq_of_apply_one
  rw [hη, adelicRegularPeriodFrame_map, ← one_mul (u.periodFrameUnit iX h f η : Af ⊗[ℚ] D),
    ← u.periodFrameUnit_spec iX h f η 1]

end Isogeny

end Langlands.AbelianScheme.ComplexExponentialSystem
