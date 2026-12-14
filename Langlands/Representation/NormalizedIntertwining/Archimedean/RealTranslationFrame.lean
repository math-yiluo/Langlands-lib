import Langlands.Representation.NormalizedIntertwining.Archimedean.RealTranslationTensorInclusion

/-! # Transporting the tensor inclusion to real paired coordinates -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.RealReductive
open scoped TensorProduct
open private translationFrechet coordinateAction coordinateAction_apply from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationModule
open private translationDiagonalUnit translationTensorRep_diagonal from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationTensor
open private complexScalarMatrix from Langlands.Representation.RealReductive.Vogan.BlockRealThetaParabolic

/-- The basis pairing used to present a real translation module. -/
structure TranslationFrame (n : ℕ) where
  perm : Equiv.Perm (Fin n)
  invol : Function.Involutive perm

namespace TranslationFrame
variable {n : ℕ} (u : TranslationFrame n) (p m : ℕ)

/-- Extension of the matrix entries from the real field. -/
def complexMatrix (g : Langlands.GeneralLinear n ℝ) : Langlands.GeneralLinear n ℂ :=
  Units.map complexScalarMatrix.toMonoidHom g

theorem complexMatrix_apply (g : Langlands.GeneralLinear n ℝ) (i j : Fin n) :
    complexMatrix g i j = (g i j : ℂ) := rfl

theorem complexMatrix_inv (g : Langlands.GeneralLinear n ℝ) :
    (complexMatrix g)⁻¹ = complexMatrix g⁻¹ := (map_inv _ g).symm

abbrev pair := realTranslationTensorPair n p m u.perm u.invol
def action : Representation ℂ (Langlands.GeneralLinear n ℝ) (TranslationTensorIndex n p m → ℂ) :=
  (translationFrechet p m u.perm u.invol).linearRepresentation

private def actEquiv (g : Langlands.GeneralLinear n ℂ) :
    TranslationTensor n p m ≃ₗ[ℂ] TranslationTensor n p m :=
  LinearEquiv.ofLinearMap (translationTensorRep n p m g) (translationTensorRep n p m g⁻¹)
    (by apply LinearMap.ext; intro x; change (translationTensorRep n p m g * translationTensorRep n p m g⁻¹) x = x
        rw [← map_mul, mul_inv_cancel, map_one]; rfl)
    (by apply LinearMap.ext; intro x; change (translationTensorRep n p m g⁻¹ * translationTensorRep n p m g) x = x
        rw [← map_mul, inv_mul_cancel, map_one]; rfl)

/-- Paired coordinates of a tensor initially written in standard coordinates. -/
def chart : TranslationTensor n p m ≃ₗ[ℂ] (TranslationTensorIndex n p m → ℂ) :=
  (actEquiv p m (blockPairedBasisUnit u.perm u.invol)⁻¹).trans (translationCoordinates n p m)

theorem action_chart (g : Langlands.GeneralLinear n ℝ) (v : TranslationTensor n p m) :
    u.action p m g (u.chart p m v) =
      u.chart p m (translationTensorRep n p m (complexMatrix g) v) := by
  let B := blockPairedBasisUnit u.perm u.invol
  let R := translationTensorRep n p m
  change coordinateAction p m u.perm u.invol g (translationCoordinates n p m (R B⁻¹ v)) =
    translationCoordinates n p m (R B⁻¹ (R (complexMatrix g) v))
  rw [coordinateAction_apply]
  change translationCoordinates n p m ((R (B⁻¹ * complexMatrix g * B) * R B⁻¹) v) =
    translationCoordinates n p m ((R B⁻¹ * R (complexMatrix g)) v)
  rw [← map_mul, ← map_mul, mul_inv_cancel_right]

theorem action_scalar (g : Langlands.GeneralLinear n ℝ) (z : ℂˣ)
    (hg : (complexMatrix g : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal (fun _ => (z : ℂ)))
    (v : TranslationTensorIndex n p m → ℂ) : u.action p m g v = v := by
  have he : complexMatrix g = translationDiagonalUnit (fun _ => z) := Units.ext hg
  obtain ⟨x,rfl⟩ := (u.chart p m).surjective v
  rw [action_chart, he]
  suffices translationTensorRep n p m (translationDiagonalUnit (fun _ => z)) = LinearMap.id by
    rw [this, LinearMap.id_apply]
  apply (translationTensorBasis n p m).ext
  intro i
  rw [translationTensorRep_diagonal, LinearMap.id_apply]
  have h (j : Fin m) : (∏ _x ∈ (i j).1.val, (z : ℂ)) * (∏ _x ∈ (i j).2.val, (↑z⁻¹ : ℂ)) = 1 := by
    rw [Finset.prod_const, Finset.prod_const, (i j).1.property, (i j).2.property,
      ← mul_pow, Units.mul_inv, one_pow]
  rw [Finset.prod_eq_one (fun j _ => h j), one_smul]
end TranslationFrame

namespace TranslationSplit
open TranslationFrame
variable {n a b : ℕ} (d : TranslationSplit n a b) (u : TranslationFrame n)
  (v : TranslationFrame a) (w : TranslationFrame b) (p q m : ℕ)

/-- The inclusion written on the actual function spaces of the finite modules. -/
def frameInclusion : (TranslationTensorIndex a p m → ℂ) ⊗[ℂ] (TranslationTensorIndex b q m → ℂ) →ₗ[ℂ]
    (TranslationTensorIndex n (p+q) m → ℂ) :=
  (u.chart (p+q) m).toLinearMap.comp ((d.tensorInclusion p q m).comp
    (TensorProduct.congr (v.chart p m).symm (w.chart q m).symm).toLinearMap)

local notation "J" => frameInclusion d u v w p q m

theorem frameInclusion_injective : Function.Injective J :=
  (u.chart (p+q) m).injective.comp (d.tensorInclusion_injective.comp
    (TensorProduct.congr (v.chart p m).symm (w.chart q m).symm).injective)

def RealTranslationFrameStatement : Prop :=
  ∀ (g : Langlands.GeneralLinear n ℝ) (l : Langlands.GeneralLinear a ℝ) (r : Langlands.GeneralLinear b ℝ),
    d.Restricts (complexMatrix g) (complexMatrix l) (complexMatrix r) →
    ∀ x, J (TensorProduct.map (v.action p m l) (w.action q m r) x) = u.action (p+q) m g (J x)

private theorem transport_intertwining {X Y Z U V W : Type}
    [AddCommMonoid X] [Module ℂ X] [AddCommMonoid Y] [Module ℂ Y]
    [AddCommMonoid Z] [Module ℂ Z] [AddCommMonoid U] [Module ℂ U]
    [AddCommMonoid V] [Module ℂ V] [AddCommMonoid W] [Module ℂ W]
    (a : X ≃ₗ[ℂ] U) (b : Y ≃ₗ[ℂ] V) (c : Z ≃ₗ[ℂ] W) (f : X ⊗[ℂ] Y →ₗ[ℂ] Z)
    (A : Module.End ℂ X) (B : Module.End ℂ Y) (C : Module.End ℂ Z)
    (A' : Module.End ℂ U) (B' : Module.End ℂ V) (C' : Module.End ℂ W)
    (ha : ∀ x, A' (a x) = a (A x)) (hb : ∀ y, B' (b y) = b (B y)) (hc : ∀ z, C' (c z) = c (C z))
    (hi : ∀ x, f (TensorProduct.map A B x) = C (f x)) :
    let t := c.toLinearMap.comp (f.comp (TensorProduct.congr a.symm b.symm).toLinearMap)
    ∀ x, t (TensorProduct.map A' B' x) = C' (t x) := by
  intro t x
  induction x using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul y z =>
    obtain ⟨y,rfl⟩ := a.surjective y
    obtain ⟨z,rfl⟩ := b.surjective z
    simp only [t, TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.congr_tmul, ha, hb, hc, LinearEquiv.symm_apply_apply]
    rw [← hi, TensorProduct.map_tmul]

theorem realTranslationFrame : RealTranslationFrameStatement d u v w p q m := by
  intro g l r h
  exact transport_intertwining (v.chart p m) (w.chart q m) (u.chart (p+q) m)
    (d.tensorInclusion p q m) (translationTensorRep a p m (complexMatrix l))
    (translationTensorRep b q m (complexMatrix r)) (translationTensorRep n (p+q) m (complexMatrix g))
    (v.action p m l) (w.action q m r) (u.action (p+q) m g)
    (v.action_chart p m l) (w.action_chart q m r) (u.action_chart (p+q) m g)
    (d.realTranslationTensorInclusion _ _ _ p q m h).2

#check RealTranslationFrameStatement
end TranslationSplit
end Langlands.NormalizedIntertwining.Archimedean
