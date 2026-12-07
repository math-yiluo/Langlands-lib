import Langlands.Algebra.BaseChangeCentralizerUnits
import Langlands.Shimura.PEL.HarrisKottwitzConjugationGeometry
import Langlands.Shimura.PEL.HarrisKottwitzNormOneChart
import Langlands.Shimura.PEL.HarrisKottwitzStableInvariants
import Langlands.TraceFormula.SingleOrbitGeometricTrace

/-! # Harris conjugacy over the real completions -/

noncomputable section

open NumberField
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open KottwitzReal TraceFormula

variable {E F A : Type*} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

private def realEmbeddings (E : Type*) [Field E] [IsTotallyReal E] :
    InfinitePlace E ≃ (E →+* ℝ) where
  toFun v := InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal v)
  invFun τ := InfinitePlace.mk (Complex.ofRealHom.comp τ)
  left_inv v := by
    change InfinitePlace.mk (Complex.ofRealHom.comp
      (InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal v))) = v
    rw [show Complex.ofRealHom.comp (InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal v)) =
        v.embedding from RingHom.ext fun x => InfinitePlace.embedding_of_isReal_apply _ x]
    exact InfinitePlace.mk_embedding v
  right_inv τ := by
    ext x
    apply Complex.ofReal_injective
    rw [InfinitePlace.embedding_of_isReal_apply,
      InfinitePlace.embedding_mk_eq_of_isReal
        (IsTotallyReal.complexEmbedding_isReal (Complex.ofRealHom.comp τ))]
    rfl

private def realCoefficient (v : InfinitePlace E) :
    letI : Algebra E ℝ := ((realEmbeddings E) v).toAlgebra
    v.Completion ≃ₐ[E] ℝ := by
  letI : Algebra E ℝ := ((realEmbeddings E) v).toAlgebra
  exact AlgEquiv.ofRingEquiv
    (f := InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal v))
    fun x => InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe (IsTotallyReal.isReal v)
      (WithAbs.toAbs v.1 x)

private def realTensor (v : InfinitePlace E) :
    (v.Completion ⊗[E] A) ≃+* Global.TotallyReal.At E A ((realEmbeddings E) v) := by
  letI : Algebra E ℝ := ((realEmbeddings E) v).toAlgebra
  exact (Algebra.TensorProduct.congr (realCoefficient v) (AlgEquiv.refl :
    A ≃ₐ[E] A)).toRingEquiv

/-- The rational real scalar extension is the product of the scalar extensions at
the real completions of the totally real field. -/
def realCompletionEquiv : (ℝ ⊗[ℚ] A) ≃+* ((v : InfinitePlace E) → v.Completion ⊗[E] A) :=
  (Global.TotallyReal.algebraEquiv E A D.totallyRealBasis).toRingEquiv.trans
    ((RingEquiv.piCongrLeft' (Global.TotallyReal.At E A) (realEmbeddings E).symm).trans
      (RingEquiv.piCongrRight fun v => (realTensor (A := A) v).symm))

private theorem realCompletionEquiv_tmul (r : ℝ) (a : A) (v : InfinitePlace E) :
    letI : Algebra E ℝ := ((realEmbeddings E) v).toAlgebra
    D.realCompletionEquiv (r ⊗ₜ[ℚ] a) v =
      (realCoefficient v).symm r ⊗ₜ[E] a := by
  let : Algebra E ℝ := ((realEmbeddings E) v).toAlgebra
  change (realTensor v).symm
    (Global.TotallyReal.algebraEquiv E A D.totallyRealBasis (r ⊗ₜ[ℚ] a) (realEmbeddings E v)) = _
  rw [Global.TotallyReal.algebraEquiv_tmul]
  rfl

private theorem realCompletionEquiv_involution (a : ℝ ⊗[ℚ] A) (v : InfinitePlace E) :
    D.realCompletionEquiv (D.rationalInvolution.baseChange ℝ a) v =
      D.involution.baseChange v.Completion (D.realCompletionEquiv a v) := by
  induction a using TensorProduct.inductionOn with
  | tmul r a =>
      rw [AlgebraInvolution.baseChange_tmul, realCompletionEquiv_tmul, realCompletionEquiv_tmul,
        AlgebraInvolution.baseChange_tmul]
      rfl
  | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]

/-- Project the underlying real unit to the completion at a real place. -/
def realCompletionUnit (v : InfinitePlace E) : (ℝ ⊗[ℚ] A)ˣ →* (v.Completion ⊗[E] A)ˣ :=
  Units.map ((Pi.evalRingHom _ v).comp D.realCompletionEquiv.toRingHom).toMonoidHom

@[simp] theorem realCompletionUnit_val (v : InfinitePlace E) (a : (ℝ ⊗[ℚ] A)ˣ) :
    (D.realCompletionUnit v a : v.Completion ⊗[E] A) = D.realCompletionEquiv a v :=
  rfl

theorem realCompletionUnit_mem_unitary_iff (a : (ℝ ⊗[ℚ] A)ˣ) :
    a ∈ (D.rationalInvolution.baseChange ℝ).unitary ↔
      ∀ v : InfinitePlace E, D.realCompletionUnit v a ∈
        (D.involution.baseChange v.Completion).unitary := by
  rw [AlgebraInvolution.mem_unitary_iff]
  simp only [AlgebraInvolution.mem_unitary_iff, realCompletionUnit_val]
  constructor
  · intro h v
    simpa only [map_mul, Pi.mul_apply, realCompletionEquiv_involution, map_one, Pi.one_apply]
      using congrFun (congrArg D.realCompletionEquiv h) v
  · intro h
    apply D.realCompletionEquiv.injective
    funext v
    simpa only [map_mul, Pi.mul_apply, realCompletionEquiv_involution, map_one, Pi.one_apply]
      using h v

local notation "s" => D.rationalInvolution
local notation "sR" => (s).baseChange ℝ
local notation "G" => (s).Points ℝ
local notation "underlying" => (sR).underlyingUnit

@[simp] theorem realCompletionUnit_diagonal (v : InfinitePlace E) (x : (s).similitudes) :
    D.realCompletionUnit v (underlying ((s).diagonalPoints ℝ x)) =
      CentralSimple.extendUnit (F := E) v.Completion ((s).underlyingUnit x) := by
  apply Units.ext
  change D.realCompletionEquiv ((1 : ℝ) ⊗ₜ[ℚ] ((s).underlyingUnit x : A)) v =
    (1 : v.Completion) ⊗ₜ[E] ((s).underlyingUnit x : A)
  rw [realCompletionEquiv_tmul, map_one]

/-- Stable real conjugacy implies ambient unit conjugacy at each of the real completions. -/
theorem realCompletionUnit_conj_of_isStablyConjugate
    {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
    {x y : G} (h : IsStablyConjugate D x y) (v : InfinitePlace E) :
    IsConj (D.realCompletionUnit v (underlying x)) (D.realCompletionUnit v (underlying y)) := by
  let τ := realEmbeddings E v
  let e := (Units.mapEquiv (realTensor (A := A) v).toMulEquiv).trans
    (Units.mapEquiv (C.equiv τ).toRingEquiv.toMulEquiv)
  have he (z : G) : e (D.realCompletionUnit v (underlying z)) = pointMatrixUnitAt D C z τ := by
    apply Units.ext
    change C.equiv τ (realTensor v (D.realCompletionEquiv z.realElement v)) =
      D.realMatrixEquiv C z.realElement τ
    change C.equiv τ (realTensor v ((realTensor v).symm
      (Global.TotallyReal.algebraEquiv E A D.totallyRealBasis z.realElement τ))) = _
    rw [RingEquiv.apply_symm_apply]
    rfl
  have hz := e.symm.toMonoidHom.map_isConj
    (isConj_pointMatrixUnitAt_of_isStablyConjugate D C h τ)
  simpa only [← he, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using hz

/-- With the Harris rank alternative, real similitude conjugacy can be realized by a
unitary conjugator at every real completion of the totally real field. -/
theorem realCompletionUnit_conj_of_isConj
    {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
    (hr : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished) {x y : G} (h : IsConj x y)
    (v : InfinitePlace E) :
    IsTwistedConjugate (D.involution.baseChange v.Completion).unitary (MonoidHom.id _)
      (D.realCompletionUnit v (underlying x)) (D.realCompletionUnit v (underlying y)) := by
  obtain ⟨k, hk⟩ := exists_normOne_conjugator D h
  have hkν : k.val ∈ (sR).multiplier.ker := by
    change k.val ∈ (multiplier (s)).ker
    rw [← normOne_eq_multiplierKernel D (fun g => D.realMultiplier_positive C hr g.val)]
    exact k.property
  let u := ((sR).unitaryEquivKernel.symm ⟨k.val, hkν⟩)
  refine ⟨D.realCompletionUnit v u.val, (D.realCompletionUnit_mem_unitary_iff _).mp u.property v, ?_⟩
  let project : G →* (v.Completion ⊗[E] A)ˣ := (D.realCompletionUnit v).comp underlying
  have hunit : project (k.val⁻¹ * x * k.val) = project y := congrArg project hk.symm
  rw [map_mul, map_mul, map_inv] at hunit
  exact hunit

/-- A family of local unitary conjugators realizes real conjugacy of two points with
equal real multiplier. -/
theorem isConj_of_realCompletionUnit_conj {x y : G} (hν : multiplier (s) x = multiplier (s) y)
    (h : ∀ v : InfinitePlace E,
      IsTwistedConjugate (D.involution.baseChange v.Completion).unitary (MonoidHom.id _)
        (D.realCompletionUnit v (underlying x)) (D.realCompletionUnit v (underlying y))) :
    IsConj x y := by
  classical
  choose u hu he using h
  let e := (Units.mapEquiv D.realCompletionEquiv.toMulEquiv).trans MulEquiv.piUnits
  let a := e.symm u
  have ha (v : InfinitePlace E) : D.realCompletionUnit v a = u v :=
    congrFun (e.apply_symm_apply u) v
  have hunit : a ∈ (sR).unitary :=
    (D.realCompletionUnit_mem_unitary_iff a).mpr fun v => (ha v).symm ▸ hu v
  let c := (sR).unitaryInclusion ⟨a, hunit⟩
  refine isConj_iff.mpr ⟨c⁻¹, ?_⟩
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · change a⁻¹ * underlying x * (a⁻¹)⁻¹ = underlying y
    apply e.injective
    funext v
    change D.realCompletionUnit v (a⁻¹ * underlying x * (a⁻¹)⁻¹) =
      D.realCompletionUnit v (underlying y)
    simpa only [map_mul, map_inv, ha, inv_inv, MonoidHom.id_apply] using he v
  · change (1 : ℝˣ)⁻¹ * multiplier (s) x * (1 : ℝˣ)⁻¹⁻¹ = multiplier (s) y
    simpa only [inv_one, one_mul, mul_one] using hν

end Langlands.Shimura.CentralSimpleUnitaryData
