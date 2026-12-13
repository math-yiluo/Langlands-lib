import Langlands.Shimura.Coefficients.SimilitudeRightFilteredMonodromy
import Langlands.Shimura.Coefficients.AlgebraicPointScalarExtension
import Langlands.Shimura.Unitary.RationalScalarExtension
import Langlands.Algebra.SemisimpleScalarExtensionProof

/-! # Filtered weights in a local Tate frame -/

noncomputable section

open Module.End Langlands.LinearAlgebra Langlands.AbelianScheme
open Langlands.Cohomology.Weights (hasWeilEigenvalues_of_pow)
open scoped TensorProduct

namespace Langlands.Shimura.AlgebraInvolution

variable {A : Type} [Ring A] [Algebra ℚ A] {σ : AlgebraInvolution ℚ A}
  (K : Type) [Field K] [Algebra ℚ K] [Algebra K ℂ]
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {V D Y : Type*} [AddCommGroup V] [Module L V] [AddCommGroup D] [Module L D]
  [AddCommGroup Y] [Module L Y]

local notation "B" => ℂ ⊗[K] (K ⊗[ℚ] A)
local notation "C" => L ⊗[ℚ] A

/-- The frame after extending scalars to the complex numbers and comparing the
rational scalar extensions through the two fields. -/
def complexTateFrame (c : C ≃ₗ[L] V) : B ≃ₗ[ℂ] ℂ ⊗[L] V :=
  ((baseChangeTowerEquiv ℚ K ℂ A).symm.trans
    (baseChangeTowerEquiv ℚ L ℂ A)).toLinearEquiv.trans (c.baseChange L ℂ _ _)

private theorem complexTateFrame_right (ψ : L →ₐ[ℚ] ℂ)
    (hψ : ∀ l, ψ l = algebraMap L ℂ l) (c : C ≃ₗ[L] V) (a : σ.Points L)
    (T : Module.End L V) (h : ∀ x, T (c x) = c (x * (a.val.1 : C))) (x : B) :
    T.baseChange ℂ (complexTateFrame K c x) = complexTateFrame K c
      (x * ((σ.towerPoints K ℂ (σ.pointsMap ψ a)).val.1 : B)) := by
  let E := (baseChangeTowerEquiv ℚ K ℂ A).symm.trans (baseChangeTowerEquiv ℚ L ℂ A)
  have he (y : C) : E (towerMap K ℂ (changeCoefficients ψ y)) = (1 : ℂ) ⊗ₜ[L] y := by
    induction y using TensorProduct.inductionOn with
    | tmul l b =>
      rw [changeCoefficients_tmul, towerMap_tmul, hψ]
      change baseChangeTowerEquiv ℚ L ℂ A ((baseChangeTowerEquiv ℚ K ℂ A).symm _) = _
      rw [baseChangeTowerEquiv_symm_tmul, one_smul, baseChangeTowerEquiv_tmul,
        show algebraMap L ℂ l = l • (1 : ℂ) by rw [Algebra.smul_def, mul_one],
        TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add y z hy hz => simp only [map_add, hy, hz, TensorProduct.tmul_add]
  change T.baseChange ℂ (c.baseChange L ℂ _ _ (E x)) =
    c.baseChange L ℂ _ _ (E (x * towerMap K ℂ (changeCoefficients ψ (a.val.1 : C))))
  rw [_root_.map_mul, he]
  generalize E x = y
  induction y using TensorProduct.inductionOn with
  | tmul t b => simp only [LinearEquiv.baseChange_tmul, LinearMap.baseChange_tmul, h,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  | add y z hy hz => simp only [add_mul, map_add, hy, hz]

variable {K} {S W : Type} [Field S] [Algebra ℚ S] [Algebra K S] [Algebra S ℂ]
  [IsScalarTower K S ℂ] [AddCommGroup W] [Module K W]

omit [Algebra L ℂ] in
private theorem actVia_trivial_baseChange (ρ : (σ.baseChange K).AlgebraicRepresentation W)
    (φ : L →ₐ[ℚ] S) (a : σ.Points L) (ha : ρ.actVia φ a = 1) :
    ρ.actVia ((IsScalarTower.toAlgHom ℚ S ℂ).comp φ) a = 1 := by
  let g := σ.towerPoints K S (σ.pointsMap φ a)
  obtain ⟨e, heq⟩ := ρ.actBaseChangeIntertwiner (T := ℂ) g
  have hg : (σ.baseChange K).pointsMap (IsScalarTower.toAlgHom K S ℂ) g =
      σ.towerPoints K ℂ (σ.pointsMap ((IsScalarTower.toAlgHom ℚ S ℂ).comp φ) a) := by
    rw [pointsMap_towerPoints σ K _ (IsScalarTower.toAlgHom ℚ S ℂ) (fun _ => rfl),
      pointsMap_apply_apply]
  apply LinearEquiv.ext
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  have he := heq y
  change ρ.act S g = 1 at ha
  rw [ha, hg] at he
  change e ((1 : Module.End S (S ⊗[K] W)).baseChange ℂ y) = _ at he
  rw [LinearMap.baseChange_one, one_apply] at he
  exact he.symm

private theorem complex_semisimple [IsSimpleRing A] [FiniteDimensional ℚ A] :
    IsSemisimpleRing (ℂ ⊗[ℚ] A) := by
  have h := (IsSimpleRing.isSemisimpleRing_iff_isArtinianRing (R := A)).mpr
    (IsArtinianRing.of_finite ℚ A)
  let Z := ↥(Subring.center A)
  let : Field Z := (IsSimpleRing.isField_center A).toField
  let : Algebra ℚ Z := (Subalgebra.center ℚ A).algebra
  let : FiniteDimensional ℚ Z := inferInstanceAs (Module.Finite ℚ (Subalgebra.center ℚ A))
  let : Algebra.FormallyEtale ℚ Z := Algebra.FormallyEtale.of_isSeparable ℚ Z
  exact Langlands.Algebra.semisimpleScalarExtension ℚ ℂ A h (Or.inr (by
    change Algebra.Etale ℚ Z
    exact ⟨‹Algebra.FormallyEtale ℚ Z›, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩))

set_option maxHeartbeats 1100000 in
/-- The filtration can be checked on the local Tate space at a positive power.
The local field and the coefficient field are compared through the given
embedding into the complex numbers. -/
theorem AlgebraicRepresentation.isWeilNumber_of_filteredTateFrame_pow
    [IsSimpleRing A] [FiniteDimensional ℚ A] [Infinite K] [FiniteDimensional K W]
    (ρ : (σ.baseChange K).AlgebraicRepresentation W) {w : ℤ}
    (hw : ρ.HasRationalScalarWeight w) (φ : L →ₐ[ℚ] S)
    (hφ : ∀ l, algebraMap S ℂ (φ l) = algebraMap L ℂ l)
    (a b : σ.Points L) (c : C ≃ₗ[L] V) {q d : ℕ} (hq : 1 < q) (hd : 0 < d)
    (hm : (Points.multiplier σ L (a ^ d) : L) = ↑(q ^ d))
    (hmb : Points.multiplier σ L b = 1) (hb : ρ.actVia φ b = 1)
    {T H : Module.End L V} {U : Module.End L Y} {e : Y →ₗ[L] V} {i : D →ₗ[L] Y}
    (hT : ∀ x, T (c x) = c (x * ((a ^ d).val.1 : C)))
    (hH : ∀ x, H (c x) = c (x * (b.val.1 : C)))
    (hf : HasSquareZeroFiltration T (H - 1) U e i)
    (hu : HasSemiabelianWeights (q ^ d) (U.baseChange ℂ) (i.baseChange ℂ))
    (z : ℂ) (hz : HasEigenvalue ((ρ.actVia φ a).toLinearMap.baseChange ℂ) z) :
    Cohomology.Weights.IsWeilNumber q w z := by
  let ψ := (IsScalarTower.toAlgHom ℚ S ℂ).comp φ
  let α : σ.Points L →* Module.End ℂ (ℂ ⊗[K] W) :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (ρ.actVia ψ)
  have hz' : (α a).HasEigenvalue z := (ρ.hasEigenvalue_actVia_baseChange_iff φ a z).mp hz
  refine hasWeilEigenvalues_of_pow (α a) hd.ne' ?_ z hz'
  intro t ht
  rw [← map_pow α] at ht
  let g := σ.towerPoints K ℂ (σ.pointsMap ψ (a ^ d))
  let h := σ.towerPoints K ℂ (σ.pointsMap ψ b)
  have hmg : (Points.multiplier (σ.baseChange K) ℂ g : ℂ) = ↑(q ^ d) := by
    rw [show g = σ.towerPoints K ℂ (σ.pointsMap ψ (a ^ d)) from rfl, towerPoints_multiplier]
    change ψ (Points.multiplier σ L (a ^ d) : L) = _
    rw [hm, map_natCast]
  have hmh : Points.multiplier (σ.baseChange K) ℂ h = 1 := by
    rw [show h = σ.towerPoints K ℂ (σ.pointsMap ψ b) from rfl, towerPoints_multiplier,
      pointsMap_multiplier, hmb, _root_.map_one]
  have htriv : ρ.act ℂ h = 1 := actVia_trivial_baseChange ρ φ b hb
  let : IsSemisimpleRing (ℂ ⊗[ℚ] A) := complex_semisimple
  let : IsSemisimpleRing B := (baseChangeTowerEquiv ℚ K ℂ A).toRingEquiv.isSemisimpleRing
  have := FiniteDimensional.of_surjective (complexTateFrame K c).toLinearMap
    (complexTateFrame K c).surjective
  have hf' := hf.baseChange ℂ
  rw [LinearMap.baseChange_sub, LinearMap.baseChange_one] at hf'
  exact ρ.isWeilNumber_of_rightFilteredMonodromy hw (complexTateFrame K c) g h
    (one_lt_pow₀ hq hd.ne') hmg hmh htriv
    (complexTateFrame_right K ψ hφ c (a ^ d) T hT)
    (complexTateFrame_right K ψ hφ c b H hH) (e := e.baseChange ℂ) (i := i.baseChange ℂ)
    (U := U.baseChange ℂ) ⟨hf', hu⟩ t ht

end Langlands.Shimura.AlgebraInvolution
