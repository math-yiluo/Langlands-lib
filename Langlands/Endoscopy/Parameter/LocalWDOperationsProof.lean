import Langlands.Endoscopy.Parameter.LocalWDOperations
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # The geometric local Weil–Deligne map preserves the ordinary operations -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open Matrix LocalKind Weil.Local Correspondence WeilDeligneRepresentation
open scoped TensorProduct
universe u v

section Monodromy
variable {W : Type u} [Group W] [TopologicalSpace W] {m n : ℕ}
    (φ : LRep nonarchimedean W m)

/-- Inverting the root parameter introduces the minus sign in the dual pair. -/
theorem deligneMonodromy_dualL : deligneMonodromy (dualL φ) = -(deligneMonodromy φ)ᵀ := by
  have h (z : ℂ) : rootAction (dualL φ) z = (rootAction φ (-z))ᵀ := by
    have hz : (deligneRoot z)⁻¹ = deligneRoot (-z) := by
      rw [SpecialLinearGroup.SL2_inv_expl]
      apply Subtype.ext
      simp [deligneRoot]
      rfl
    change ((φ.val (deligneIn nonarchimedean W (deligneRoot z)))⁻¹).valᵀ = _
    rw [← map_inv, ← map_inv, hz]
  ext i j
  have hd := hasDerivAt_rootAction (dualL φ) i j
  simp only [h, transpose_apply] at hd
  apply hd.unique
  simpa only [Function.comp_def, Pi.neg_apply, mul_neg, mul_one, Matrix.neg_apply, transpose_apply] using!
    (HasDerivAt.comp 0 (h₂ := fun z => rootAction φ z j i)
      (h₂' := deligneMonodromy φ j i) (by simpa using hasDerivAt_rootAction φ j i)
      (hasDerivAt_id' (0 : ℂ)).neg)

theorem deligneMonodromy_twistL (χ : W →ₜ* ℂˣ) :
    deligneMonodromy (twistL χ φ) = deligneMonodromy φ := by
  have h (z : ℂ) : rootAction (twistL χ φ) z = rootAction φ z := by
    change (GeneralLinearGroup.scalar _ (χ 1) * φ.val _).val = _
    rw [map_one, map_one, one_mul]
  simp only [deligneMonodromy, h]

theorem deligneMonodromy_characterL (χ : W →ₜ* ℂˣ) :
    deligneMonodromy (characterL χ) = 0 := by
  unfold characterL
  rw [deligneMonodromy_twistL]
  ext i j
  change deriv (fun _ : ℂ => (1 : Matrix (Fin 1) (Fin 1) ℂ) i j) 0 = 0
  simp

/-- Entrywise differentiation of the Kronecker product at the identity. -/
theorem deligneMonodromy_tensorL (ψ : LRep nonarchimedean W n) :
    deligneMonodromy (tensorL φ ψ) =
      tensorMatrix (deligneMonodromy φ) (1 : Matrix (Fin n) (Fin n) ℂ) +
      tensorMatrix (1 : Matrix (Fin m) (Fin m) ℂ) (deligneMonodromy ψ) := by
  have hzero {k : ℕ} (ρ : LRep nonarchimedean W k) : rootAction ρ 0 = 1 := by
    have hz : deligneRoot 0 = 1 := by
      apply Subtype.ext
      exact Matrix.one_fin_two.symm
    rw [rootAction, hz, map_one, map_one, Units.val_one]
  ext i j
  apply (hasDerivAt_rootAction (tensorL φ ψ) i j).unique
  let a := finProdFinEquiv.symm i
  let b := finProdFinEquiv.symm j
  have hd := (hasDerivAt_rootAction φ a.1 b.1).mul (hasDerivAt_rootAction ψ a.2 b.2)
  rw [hzero, hzero] at hd
  exact hd

end Monodromy

private abbrev Coord (n : ℕ) := ULift.{v} (Fin n → ℂ)

private def dotDual (n : ℕ) : Coord.{v} n ≃ₗ[ℂ] Module.Dual ℂ (Coord.{v} n) :=
  ULift.moduleEquiv.trans ((dotProductEquiv ℂ (Fin n)).trans ULift.moduleEquiv.dualMap)

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

/-- Dot product gives a linear identification with the ordinary dual. -/
def localWDPairDualEquiv {n : ℕ} (φ : LRep nonarchimedean (localWeilGroup F) n) :
    WeilDeligneRepresentation.Equiv (localWDPair.{u,v} F (dualL φ))
      (localWDPair.{u,v} F φ).dual where
  representationEquiv := Representation.Equiv.mk (dotDual n) (by
    intro w
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    let A := wdWeil (localGeometricNorm F) φ
    change (((A w)⁻¹).valᵀ *ᵥ x.down) ⬝ᵥ y.down = x.down ⬝ᵥ ((A w⁻¹).val *ᵥ y.down)
    rw [map_inv, mulVec_transpose, dotProduct_mulVec])
  comm_monodromy := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    change (deligneMonodromy (dualL φ) *ᵥ x.down) ⬝ᵥ y.down =
      -(x.down ⬝ᵥ (deligneMonodromy φ *ᵥ y.down))
    rw [deligneMonodromy_dualL, neg_mulVec, neg_dotProduct, mulVec_transpose, dotProduct_mulVec]

theorem localWDClass_dual (n : ℕ+) (X : LClass nonarchimedean (localWeilGroup F) n) :
    ParameterRelations.IsDualOf (localWDClass.{u,v} F n X) (localWDClass F n (dualLClass X)) := by
  induction X using Quotient.inductionOn with
  | _ φ => exact (classOf_eq_iff _ _).mpr ⟨localWDPairDualEquiv F φ⟩

/-- The same vector space with the Weil action multiplied by the character. -/
def localWDPairTwistEquiv {n : ℕ} (χ : localWeilGroup F →ₜ* ℂˣ)
    (φ : LRep nonarchimedean (localWeilGroup F) n) :
    WeilDeligneRepresentation.Equiv (localWDPair.{u,v} F (twistL χ φ))
      (WeilDeligneRepresentation.twist χ.toMonoidHom (localWDPair.{u,v} F φ)) := by
  refine ⟨Representation.Equiv.mk (LinearEquiv.refl ℂ (Coord.{v} n)) ?_, ?_⟩
  · intro w
    have h : (wdWeil (localGeometricNorm F) (twistL χ φ) w).val =
        (χ w : ℂ) • (wdWeil (localGeometricNorm F) φ w).val := by
      change (GeneralLinearGroup.scalar (Fin n) (χ w) * wdWeil (localGeometricNorm F) φ w).val = _
      rw [Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
        ← Matrix.smul_eq_diagonal_mul]
    exact (congrArg (wdCoordinates.{v} n) h).trans (map_smul (wdCoordinates.{v} n) _ _)
  · exact congrArg (wdCoordinates.{v} n) (deligneMonodromy_twistL φ χ)

theorem localWDClass_twist (n : ℕ+) (χ : localWeilGroup F →ₜ* ℂˣ)
    (X : LClass nonarchimedean (localWeilGroup F) n) :
    ParameterRelations.IsTwistOf χ.toMonoidHom (localWDClass.{u,v} F n X)
      (localWDClass F n (twistLClass χ X)) := by
  induction X using Quotient.inductionOn with
  | _ φ => exact (classOf_eq_iff _ _).mpr ⟨localWDPairTwistEquiv F χ φ⟩

theorem localWDClass_character (χ : localWeilGroup F →ₜ* ℂˣ) :
    IsRankOneParameterCharacter F χ.toMonoidHom (localWDClass.{u,v} F 1 (characterLClass χ)) := by
  let e : ℂ ≃ₗ[ℂ] Coord.{v} 1 :=
    (LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm.trans ULift.moduleEquiv.symm
  refine ⟨localWDPair.{u,v} F (characterL χ), rfl, ⟨⟨Representation.Equiv.mk e ?_, ?_⟩⟩⟩
  · intro w
    refine LinearMap.ext fun x => ?_
    change e ((χ w : ℂ) • x) = wdCoordinates.{v} 1 (GeneralLinearGroup.scalar _ (χ w) * 1).val (e x)
    rw [mul_one, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
      map_smul, map_one]
    exact map_smul e (χ w : ℂ) (x : ℂ)
  · change e.toLinearMap.comp 0 = (wdCoordinates.{v} 1 (deligneMonodromy (characterL χ))).comp e.toLinearMap
    rw [deligneMonodromy_characterL, map_zero, LinearMap.comp_zero, LinearMap.zero_comp]

theorem localWDClass_determinant (n : ℕ+) (X : LClass nonarchimedean (localWeilGroup F) n) :
    parameterDeterminant F (localWDClass.{u,v} F n X) = determinantLClass X := by
  induction X using Quotient.inductionOn with
  | _ φ =>
    apply MonoidHom.ext
    intro w
    rw [show Quotient.mk _ φ = lClassOf φ from rfl,
      determinantLClass_apply φ w ((localGeometricNorm F).diagonal w)]
    apply Units.ext
    let M := (wdWeil (localGeometricNorm F) φ w).val
    let e : (Fin n → ℂ) ≃ₗ[ℂ] Coord.{v} n := ULift.moduleEquiv.symm
    change LinearMap.det (e.conj (toLin' M)) = Matrix.det M
    exact (LinearMap.det_conj (toLin' M) e).trans (LinearMap.det_toLin' M)

private def coordBasis (k : ℕ) : Module.Basis (Fin k) ℂ (Coord.{v} k) :=
  (Pi.basisFun ℂ (Fin k)).map ULift.moduleEquiv.symm

private def tensorCoords (m n : ℕ) :
    (Coord.{v} m ⊗[ℂ] Coord.{v} n) ≃ₗ[ℂ] Coord.{v} (m*n) :=
  (((coordBasis m).tensorProduct (coordBasis n)).reindex finProdFinEquiv).equivFun.trans
    ULift.moduleEquiv.symm

private theorem tensorCoords_tmul {m n : ℕ} (x : Coord.{v} m) (y : Coord.{v} n)
    (i : Fin m) (j : Fin n) :
    (tensorCoords m n (x ⊗ₜ[ℂ] y)).down (finProdFinEquiv (i,j)) = x.down i * y.down j := by
  unfold tensorCoords
  rw [LinearEquiv.trans_apply]
  change (((coordBasis m).tensorProduct (coordBasis n)).reindex
    finProdFinEquiv).equivFun (x ⊗ₜ[ℂ] y) (finProdFinEquiv (i,j)) = _
  rw [Module.Basis.equivFun_apply, Module.Basis.repr_reindex_apply,
    Equiv.symm_apply_apply, Module.Basis.tensorProduct_repr_tmul_apply]
  simp [coordBasis, mul_comm]

private theorem tensorCoords_map {m n : ℕ} (X : Matrix (Fin m) (Fin m) ℂ)
    (Y : Matrix (Fin n) (Fin n) ℂ) :
    (tensorCoords.{v} m n).toLinearMap ∘ₗ
        TensorProduct.map (wdCoordinates m X) (wdCoordinates n Y) =
      wdCoordinates (m*n) (tensorMatrix X Y) ∘ₗ (tensorCoords m n).toLinearMap := by
  apply TensorProduct.ext'
  intro x y
  rw [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.comp_apply]
  apply ULift.ext
  funext k
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
  rw [LinearEquiv.coe_coe, tensorCoords_tmul]
  change (X *ᵥ x.down) i * (Y *ᵥ y.down) j =
    (tensorMatrix X Y *ᵥ (tensorCoords m n (x ⊗ₜ[ℂ] y)).down) (finProdFinEquiv (i,j))
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [tensorCoords_tmul]
  simp [tensorMatrix]
  ring

/-- Tensor coordinates intertwine the Weil action and the two monodromy summands. -/
def localWDPairTensorEquiv {m n : ℕ} (φ : LRep nonarchimedean (localWeilGroup F) m)
    (ψ : LRep nonarchimedean (localWeilGroup F) n) :
    WeilDeligneRepresentation.Equiv
      (tensor (localWDPair.{u,v} F φ) (localWDPair.{u,v} F ψ))
      (localWDPair.{u,v} F (tensorL φ ψ)) := by
  refine ⟨Representation.Equiv.mk (tensorCoords.{v} m n) ?_, ?_⟩
  · intro w
    exact tensorCoords_map (wdWeil (localGeometricNorm F) φ w).val
      (wdWeil (localGeometricNorm F) ψ w).val
  · have h₁ := tensorCoords_map.{v} (deligneMonodromy φ) (1 : Matrix (Fin n) (Fin n) ℂ)
    have h₂ := tensorCoords_map.{v} (1 : Matrix (Fin m) (Fin m) ℂ) (deligneMonodromy ψ)
    rw [map_one] at h₁ h₂
    have h := congrArg (wdCoordinates.{v} (m*n)) (deligneMonodromy_tensorL φ ψ)
    rw [map_add] at h
    have he := congrArg (fun A => A ∘ₗ (tensorCoords.{v} m n).toLinearMap) h
    rw [LinearMap.add_comp, ← h₁, ← h₂, ← LinearMap.comp_add] at he
    exact he.symm

theorem localWDClass_tensor (m n : ℕ+) (X : LClass nonarchimedean (localWeilGroup F) m)
    (Y : LClass nonarchimedean (localWeilGroup F) n) :
    parameterForget F (localWDClass.{u,v} F (m*n) (tensorLClass X Y)) =
      tensorClass (parameterForget F (localWDClass.{u,v} F m X))
        (parameterForget F (localWDClass.{u,v} F n Y)) := by
  induction X using Quotient.inductionOn with
  | _ φ =>
    induction Y using Quotient.inductionOn with
    | _ ψ => exact (classOf_eq_iff _ _).mpr ⟨(localWDPairTensorEquiv F φ ψ).symm⟩

theorem localWDOperations : LocalWDOperationsStatement.{u,v} := by
  intro p _ F
  exact ⟨localWDClass_dual F, localWDClass_character F, localWDClass_twist F,
    localWDClass_determinant F, localWDClass_tensor F⟩

end Langlands.Endoscopy.Parameter
