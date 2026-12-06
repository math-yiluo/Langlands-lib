import Langlands.Shimura.Unitary.KottwitzSatakeTriangular
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # The topology of graded upper unipotent coordinates -/

noncomputable section

open NumberField Topology
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000

universe u v w uS

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {S : Type uS} [Field S] [Algebra ℚ S]
variable [Module.Finite ℚ A] [TopologicalSpace S] [IsTopologicalRing S]
variable (C : GeometricChart c θ) (e : S →ₐ[ℚ] PadicAlgCl p)

local notation "R" => S ⊗[ℚ] A
local notation "G" => σ.rationalInvolution.Points S
local notation "U" => upperUnipotentGroup C e
local notation "V" => upperSkewTensor C e
local notation "Vd" => upperSkewDegree C e
local notation "F" => upperTensorFiltration C e
local notation "T" => upperUnipotentTensor C e

private local instance tensorTopology : TopologicalSpace R := moduleTopology S R
private local instance : IsModuleTopology S R := ⟨rfl⟩
private local instance : IsTopologicalRing R := IsModuleTopology.isTopologicalRing S R

omit [Module.Finite ℚ A] [IsTopologicalRing S] [IsScalarTower E K A] [IsScalarTower ℚ K A] in
private theorem continuous_tensorValue :
    Continuous (fun g : G => ((g.1.1 : Rˣ) : R)) :=
  Units.continuous_val.comp (continuous_fst.comp continuous_subtype_val)

omit [Module.Finite ℚ A] [IsTopologicalRing S] [IsScalarTower E K A] in
theorem continuous_upperUnipotentTensor : Continuous (T : U → R) :=
  (continuous_tensorValue (σ := σ) (S := S)).comp continuous_subtype_val

/-- The upper unipotent subgroup is closed in the similitude group. -/
theorem isClosed_upperUnipotentGroup [T2Space S]
    (f : BaseField p →ₐ[ℚ] S) (he : e.comp f = baseEmbedding p) :
    IsClosed (U : Set G) := by
  let : T2Space R := (AlgebraInvolution.coordinateEquiv S
    (Module.finBasis ℚ A)).toHomeomorph.isEmbedding.t2Space
  let P := matrixPositionProjection c f (fun k l : Fin n => k.val < l.val)
  have hP (x : R) : P x = x ↔ x ∈ F 1 := by
    constructor
    · intro hx i k l hkl
      have h := congrArg (fun y : R => C.coordinatesOver e y i k l) hx
      change C.coordinatesOver e (matrixPositionProjection c f
        (fun k l : Fin n => k.val < l.val) x) i k l = _ at h
      rw [C.coordinatesOver_matrixPositionProjection f he,
        ite_eq_right (by omega : ¬ k.val < l.val)] at h
      exact h.symm
    · intro hx
      apply C.coordinatesOver_injective e
      funext i
      ext k l
      change C.coordinatesOver e (matrixPositionProjection c f
        (fun k l : Fin n => k.val < l.val) x) i k l = _
      rw [C.coordinatesOver_matrixPositionProjection f he]
      by_cases h : k.val < l.val
      · rw [ite_eq_left h]
      · rw [ite_eq_right h, hx i k l (by omega)]
  let m := AlgebraInvolution.Points.multiplier σ.rationalInvolution S
  let z : G → R := fun g => (g.1.1 : R) - 1
  have hz : Continuous z := (continuous_tensorValue (σ := σ) (S := S)).sub continuous_const
  rw [show (U : Set G) = {g | m g = 1} ∩ {g | P (z g) = z g} by
    ext g
    change g ∈ U ↔ m g = 1 ∧ P (z g) = z g
    rw [hP, mem_upperUnipotentGroup_iff]
    exact and_congr_right fun _ => (unipotent_tensor_sub_one_mem_iff C e).symm]
  exact (isClosed_eq (AlgebraInvolution.Points.continuous_multiplier _ _) continuous_const).inter
    (isClosed_eq ((IsModuleTopology.continuous_of_linearMap P).comp hz) hz)

private theorem continuous_cayleyPolynomial (m : ℕ) :
    Continuous (unipotentCayleyTensor (A := A) (S := S) m : R → R) := by
  change Continuous (fun x : R => (1 + x) * ∑ j ∈ Finset.range m, x ^ j)
  exact (continuous_const.add (continuous_id : Continuous (id : R → R))).mul
    (continuous_finsetSum _ fun j _ => continuous_id.pow j)

private theorem continuous_uncayleyPolynomial (m : ℕ) :
    Continuous (unipotentUncayleyTensor (A := A) (S := S) m : R → R) := by
  change Continuous (fun g : R =>
    ((2 : S)⁻¹ • ∑ j ∈ Finset.range m, ((2 : S)⁻¹ • (1 - g)) ^ j) * (g - 1))
  exact ((continuous_finsetSum _ fun j _ =>
    ((continuous_const.sub continuous_id).const_smul (2 : S)⁻¹).pow j).const_smul
    (2 : S)⁻¹).mul (continuous_id.sub continuous_const)

omit [Module.Finite ℚ A] [TopologicalSpace S] [IsTopologicalRing S] in
private theorem inverse_tensorValue_eq_sum (g : U) :
    T g⁻¹ = ∑ j ∈ Finset.range n, (1 - T g) ^ j := by
  have hnil := pow_eq_zero_of_mem_upperTensorFiltration C e (show 1 - T g ∈ F 1 by
    rw [← neg_sub]
    exact (F 1).neg_mem (upperUnipotentTensor_sub_one_mem C e g))
  have hsum : (∑ j ∈ Finset.range n, (1 - T g) ^ j) * T g = 1 := by
    conv_lhs =>
      rhs
      rw [← sub_sub_cancel 1 (T g)]
    rw [geom_sum_mul_neg, hnil, sub_zero]
  calc
    T g⁻¹ = ((∑ j ∈ Finset.range n, (1 - T g) ^ j) * T g) * T g⁻¹ := by
      rw [hsum, one_mul]
    _ = _ := by rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

variable [CharZero S] (hn : 0 < n)

local notation "ca" => upperUnipotentCayley C e hn

private theorem continuous_cayley : Continuous (ca : V → U) := by
  have hval : Continuous (fun x : V => T (ca x)) := by
    have hpoly : Continuous (fun x : V => unipotentCayleyTensor n (x : R)) :=
      (continuous_cayleyPolynomial (A := A) (S := S) n).comp continuous_subtype_val
    simpa only [← show ∀ x : V, T (ca x) = unipotentCayleyTensor n (x : R)
      from upperUnipotentCayley_tensor C e hn] using hpoly
  have hinv : Continuous (fun x : V => T (ca x)⁻¹) := by
    simp only [inverse_tensorValue_eq_sum]
    exact continuous_finsetSum _ fun j _ => (continuous_const.sub hval).pow j
  have hu : Continuous (fun x : V => ((ca x : G).1.1 : Rˣ)) :=
    Units.continuous_iff.mpr ⟨hval, hinv⟩
  have hm (x : V) : (ca x : G).1.2 = 1 :=
    ((mem_upperUnipotentGroup_iff C e).mp (ca x).2).1
  have hpair : Continuous (fun x : V => (ca x : G).1) := by
    change Continuous (fun x : V => (((ca x : G).1.1 : Rˣ), (ca x : G).1.2))
    simp only [hm]
    exact hu.prodMk continuous_const
  exact (hpair.subtype_mk _).subtype_mk _

/-- The upper unipotent Cayley map for the module and subgroup topologies. -/
def upperUnipotentCayleyHomeomorph : V ≃ₜ U where
  toEquiv := ca
  continuous_toFun := continuous_cayley C e hn
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    change Continuous (fun x : U => ((ca).symm x : R))
    simp only [upperUnipotentCayley_symm_tensor]
    exact (continuous_uncayleyPolynomial (A := A) (S := S) n).comp
      (continuous_upperUnipotentTensor C e)

variable (f : BaseField p →ₐ[ℚ] S) (he : e.comp f = baseEmbedding p)

/-- The subgroup topology agrees with the product topology of the skew superdiagonals. -/
def upperUnipotentGradedHomeomorph : U ≃ₜ (∀ d : Fin n, Vd d) :=
  (upperUnipotentCayleyHomeomorph C e hn).symm.trans
    { toEquiv := (upperSkewGrading C e hn f he).toEquiv
      continuous_toFun := by
        apply continuous_pi
        intro d
        exact ((IsModuleTopology.continuous_of_linearMap
          (matrixPositionProjection c f (fun k l : Fin n => l.val = k.val + d.val))).comp
          continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        change Continuous (fun y : ∀ d : Fin n, Vd d =>
          ∑ d, Submodule.inclusion (upperSkewDegree_le C e d) (y d))
        exact continuous_finsetSum _ fun d _ =>
          (continuous_subtype_val.comp (continuous_apply d)).subtype_mk _ }

end Langlands.Shimura.KottwitzLocal
