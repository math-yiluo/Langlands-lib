import Langlands.AbelianScheme.Tate.ComplexRegularFrameIso

/-! # Weil frames and Weil adjoints from complex period data -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL

section RegularMulRight

variable {A : Type*} [Ring A] [Algebra ℚ A] {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Right multiplication by a unit, as a left-linear automorphism of the
scalar-extended regular module. -/
def regularMulRightOperator (w : (R ⊗[ℚ] A)ˣ) :
    letI := scalarExtensionAlgebraModule A A R
    (R ⊗[ℚ] A) ≃ₗ[A ⊗[ℚ] R] (R ⊗[ℚ] A) := by
  letI := scalarExtensionAlgebraModule A A R
  exact
    { toFun := fun x => x * (w : R ⊗[ℚ] A)
      invFun := fun x => x * ((w⁻¹ : (R ⊗[ℚ] A)ˣ) : R ⊗[ℚ] A)
      map_add' := fun x y => add_mul x y _
      map_smul' := fun a x => by
        change (a • x) * (w : R ⊗[ℚ] A) = a • (x * (w : R ⊗[ℚ] A))
        rw [scalarExtensionRegular_smul, scalarExtensionRegular_smul, mul_assoc]
      left_inv := fun x => Units.mul_inv_cancel_right x w
      right_inv := fun x => Units.inv_mul_cancel_right x w }

theorem regularMulRightOperator_apply (w : (R ⊗[ℚ] A)ˣ) (x : R ⊗[ℚ] A) :
    letI := scalarExtensionAlgebraModule A A R
    regularMulRightOperator w x = x * (w : R ⊗[ℚ] A) :=
  rfl

end RegularMulRight

end Langlands.Shimura.PEL

namespace Langlands.AbelianScheme.ComplexExponentialSystem

open Global Langlands.Shimura.PEL Langlands.AlgebraicGeometry.Picard
open Langlands.Scheme.Modules Langlands.SchemeModule Langlands.GroupScheme

local notation "Af" => FiniteAdeles ℚ
local notation "P" => (fun _ : ℕ => True)

section Frames

variable (u : ComplexExponentialSystem) {X : AbelianScheme ComplexBase}
  {D : Type} [Ring D] [Algebra ℚ D] (i : D →ₐ[ℚ] Rationalization.End X)
  (h : RationalProfiniteIntegerAdeleComparison)

/-- The finite-adelic Tate frame of a rational regular period frame,
precomposed with right multiplication by a finite-adelic unit. -/
def unitAdelicFrame (f : u.RegularPeriodFrame i) (w : (Af ⊗[ℚ] D)ˣ) :
    letI := scalarExtensionAlgebraModule D D Af
    Tate.AdelicFrame X h i (Af ⊗[ℚ] D) (𝟙 ComplexBase) := by
  letI := scalarExtensionAlgebraModule D D Af
  exact (regularMulRightOperator w).trans (u.adelicRegularPeriodFrame i h f)

theorem unitAdelicFrame_apply (f : u.RegularPeriodFrame i) (w : (Af ⊗[ℚ] D)ˣ)
    (x : Af ⊗[ℚ] D) :
    u.unitAdelicFrame i h f w x = u.adelicRegularPeriodFrame i h f (x * (w : Af ⊗[ℚ] D)) :=
  rfl

/-- The frame unit of the frame built from a unit is that unit. -/
theorem periodFrameUnit_unitAdelicFrame (f : u.RegularPeriodFrame i) (w : (Af ⊗[ℚ] D)ˣ) :
    u.periodFrameUnit i h f (u.unitAdelicFrame i h f w) = w :=
  u.periodFrameUnit_eq_of_apply_one i h f _ w (by rw [unitAdelicFrame_apply, one_mul])

end Frames

section Weil

variable (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (u : ComplexExponentialSystem) {X : AbelianScheme ComplexBase}
  (hX : HasDualScheme X) (geometry : DualSchemeGeometry X hX)
  (MX : LineBundle ((relativeSpace X.X.hom).obj (dualScheme X hX)))
  (evaluation : tensorObj (poincareFamily X hX).obj.carrier MX.obj ≅
    structureSheaf ((relativeSpace X.X.hom).obj (dualScheme X hX)))
  {D : Type} [Ring D] [Algebra ℚ D] (i : D →ₐ[ℚ] Rationalization.End X)
  (h : RationalProfiniteIntegerAdeleComparison)

local notation "DX" => dualAbelianSchemeFromEvaluation X hX geometry preservation MX
  evaluation stability composition unitCoherence associativity comparison symmetry
local notation "finiteValue" => complexPolarizationWeilValue preservation composition
  unitCoherence associativity comparison symmetry stability X (u.obj X) hX geometry MX
  evaluation
local notation "along" => rationalWeilAlongHom0BilinearMap preservation composition
  unitCoherence associativity comparison symmetry stability hX geometry MX evaluation
  compatibility complexTest

/-- If right multiplication by a finite-adelic unit `w` carries the scalar
extension of the normalized period form to a unit multiple of the scalar
extension of a rational form `ψ`, then the Tate frame of `w` is an actual
Weil-compatible frame for `ψ`. -/
def unitWeilFrame (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (lam : X ⟶ DX)
    (f : u.RegularPeriodFrame i) (Ω : ComplexRiemannForm (u.obj X).periodLattice)
    (hB : ∀ (n : ℕ) (hn : 0 < n) (x y : (u.obj X).periodLattice),
      finiteValue lam n hn x y =
        TateTwist.Divisibility.complexExponentialRoot ε n ^ Ω.integralForm x y)
    (ψ : LinearMap.BilinForm ℚ D) (w : (Af ⊗[ℚ] D)ˣ) (c : Afˣ)
    (hc : ∀ x y : Af ⊗[ℚ] D,
      (u.normalizedRegularForm i f Ω).baseChange Af (x * (w : Af ⊗[ℚ] D))
          (y * (w : Af ⊗[ℚ] D)) =
        (c : Af) * ψ.baseChange Af x y) :
    Tate.WeilAdelicFrame preservation composition unitCoherence associativity comparison
      symmetry stability hX geometry MX evaluation compatibility lam h i D ψ
      (𝟙 ComplexBase) := by
  letI := scalarExtensionAlgebraModule D D Af
  letI := Tate.finiteAdeleAlgebraModule X (Over.mk (𝟙 ComplexBase)) P h i
  letI := GroupScheme.Tate.finiteAdeleModule X.toGrp (Over.mk (𝟙 ComplexBase)) P h
  letI := u.periodModule i
  letI := u.periodModule_isScalarTower i
  letI := TateTwist.Divisibility.finiteAdeleModule Γ(complexTest.left, ⊤) P h
  let b := TateTwist.Divisibility.finiteAdeleBasisOf h (complexGeometricExponentialBasis ε hε)
  refine ⟨u.unitAdelicFrame i h f w, (formCompatible_iff _ _ _ b).mpr ⟨-c, fun x y => ?_⟩⟩
  have hN := u.normalizedRegularForm_baseChange i f Ω Af (x * (w : Af ⊗[ℚ] D))
    (y * (w : Af ⊗[ℚ] D))
  rw [hc] at hN
  rw [unitAdelicFrame_apply, unitAdelicFrame_apply, adelicRegularPeriodFrame_apply,
    adelicRegularPeriodFrame_apply,
    adelicWeil_adelicRationalPeriodEquiv preservation composition unitCoherence associativity
      comparison symmetry stability compatibility (u.obj X) hX geometry MX evaluation h ε hε
      lam Ω.integralForm hB]
  congr 1
  rw [Units.val_neg, neg_mul, hN, neg_neg]
  rfl

include h in
/-- If two actual rational endomorphisms are adjoint for the rational
Riemann form of a polarization, they are adjoint for the actual rational Weil
pairing pulled back along that polarization. -/
theorem rationalWeilAdjoint_of_riemannForm (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (lam : X ⟶ DX)
    (Ω : ComplexRiemannForm (u.obj X).periodLattice)
    (hB : ∀ (n : ℕ) (hn : 0 < n) (x y : (u.obj X).periodLattice),
      finiteValue lam n hn x y =
        TateTwist.Divisibility.complexExponentialRoot ε n ^ Ω.integralForm x y)
    (f g : Hom0 X X)
    (hΩ : ∀ v w : ℚ ⊗[ℤ] (u.obj X).periodLattice,
      (u.obj X).rationalRiemannForm Ω (u.rationalPeriodMap f v) w =
        (u.obj X).rationalRiemannForm Ω v (u.rationalPeriodMap g w))
    (x y : Tate.RationalFull X complexTest) :
    along (Rationalization.ofHom lam) P (Tate.rationalHomMap complexTest P f x) y =
      along (Rationalization.ofHom lam) P x (Tate.rationalHomMap complexTest P g y) := by
  let := Tate.finiteAdeleModule X complexTest P h
  let := TateTwist.Divisibility.finiteAdeleModule Γ(complexTest.left, ⊤) P h
  have := TateTwist.Divisibility.finiteAdeleModule_scalarTower Γ(complexTest.left, ⊤) P h
  obtain ⟨v, rfl⟩ := ((u.obj X).adelicRationalPeriodEquiv h).surjective x
  obtain ⟨w, rfl⟩ := ((u.obj X).adelicRationalPeriodEquiv h).surjective y
  rw [adelicRationalPeriodEquiv_naturality, adelicRationalPeriodEquiv_naturality,
    rationalWeilAlongHom0BilinearMap_ofHom,
    ← adelicWeilAlongHomBilinearMap_apply preservation composition unitCoherence
      associativity comparison symmetry stability hX geometry MX evaluation compatibility
      complexTest lam P h,
    ← adelicWeilAlongHomBilinearMap_apply preservation composition unitCoherence
      associativity comparison symmetry stability hX geometry MX evaluation compatibility
      complexTest lam P h,
    adelicWeil_adelicRationalPeriodEquiv preservation composition unitCoherence associativity
      comparison symmetry stability compatibility (u.obj X) hX geometry MX evaluation h ε hε
      lam Ω.integralForm hB,
    adelicWeil_adelicRationalPeriodEquiv preservation composition unitCoherence associativity
      comparison symmetry stability compatibility (u.obj X) hX geometry MX evaluation h ε hε
      lam Ω.integralForm hB]
  congr 1
  induction v using TensorProduct.inductionOn with
  | add v v' hv hv' => simp only [map_add, LinearMap.add_apply, hv, hv']
  | tmul a v =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' => simp only [map_add, hw, hw']
    | tmul b w =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        LinearMap.BilinForm.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul]
      have := hΩ v w
      simp only [ComplexExponential.rationalRiemannForm] at this
      rw [this]

end Weil

end Langlands.AbelianScheme.ComplexExponentialSystem
