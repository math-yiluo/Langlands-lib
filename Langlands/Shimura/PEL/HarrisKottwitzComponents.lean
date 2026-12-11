import Langlands.Shimura.PEL.HarrisKottwitzRealTests
import Langlands.Shimura.Unitary.SignatureUnitaryConnected
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.RingTheory.TensorProduct.Finite

/-! # Connected components of the Harris real adjoint quotient -/

noncomputable section

open Algebra NumberField Topology
open scoped TensorProduct Matrix.Norms.L2Operator

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "B" => (ℝ ⊗[ℚ] A)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

include C in
/-- Every multiplier-one real point is joined to the identity by a continuous
curve of multiplier-one points in the actual group. -/
theorem exists_multiplierOne_curve (g : G) (hg : multiplier σ g = 1) :
    ∃ γ : ℝ → G, Continuous γ ∧ γ 0 = 1 ∧ γ 1 = g ∧
      ∀ t, multiplier σ (γ t) = 1 := by
  classical
  let e := D.realMatrixEquiv C
  let r (τ : E →+* ℝ) := if τ = C.distinguished then n - 1 else n
  let u := MulEquiv.piUnits (Units.map e.toMonoidHom g.1.1)
  have hgmat (τ : E →+* ℝ) :
      (u τ : M) * signatureAdjoint n (r τ) (u τ : M) = 1 := by
    have h := (AlgebraInvolution.baseChange σ ℝ).mem_similitudes_iff g.val |>.mp g.property
    change (g.1.1 : B) * AlgebraInvolution.baseChange σ ℝ (g.1.1 : B) =
      algebraMap ℝ B (multiplier σ g : ℝ) at h
    rw [hg, Units.val_one, map_one] at h
    have he := congrArg e h
    change D.realMatrixEquiv C (_ * _) = D.realMatrixEquiv C 1 at he
    rw [map_mul, D.realMatrixEquiv_involution, map_one] at he
    exact congrFun he τ
  let p (τ : E →+* ℝ) : signatureUnitary n (r τ) :=
    ⟨u τ, ((signatureAdjoint n (r τ)).mem_unitary_iff (u τ)).mpr (hgmat τ)⟩
  choose α hα hα₀ hα₁ using
    fun τ : E →+* ℝ => exists_signatureUnitary_curve (r τ) (p τ)
  let U (t : ℝ) : ((E →+* ℝ) → M)ˣ := MulEquiv.piUnits.symm fun τ => (α τ t).val
  let v (t : ℝ) : Bˣ := Units.map e.symm.toMonoidHom (U t)
  let γ (t : ℝ) : G := ⟨(v t, 1), by
    apply ((AlgebraInvolution.baseChange σ ℝ).mem_similitudes_iff _).mpr
    change (v t : B) * AlgebraInvolution.baseChange σ ℝ (v t : B) = algebraMap ℝ B 1
    rw [map_one]
    apply e.injective
    change D.realMatrixEquiv C (_ * _) = D.realMatrixEquiv C 1
    rw [map_mul, D.realMatrixEquiv_involution, map_one]
    funext τ
    change e (e.symm (U t : (E →+* ℝ) → M)) τ *
      signatureAdjoint n (r τ) (e (e.symm (U t : (E →+* ℝ) → M)) τ) = 1
    rw [AlgEquiv.apply_symm_apply]
    exact ((signatureAdjoint n (r τ)).mem_unitary_iff _).mp (α τ t).property⟩
  let : Module.Finite ℚ A := D.finite_rat
  let : TopologicalSpace B := moduleTopology ℝ B
  let : FiniteDimensional ℝ ((E →+* ℝ) → M) := Module.Finite.of_surjective e.toLinearMap e.surjective
  let : ContinuousAdd B := ModuleTopology.continuousAdd ℝ B
  let : ContinuousSMul ℝ B := ModuleTopology.continuousSMul ℝ B
  have hU : Continuous U := ContinuousMulEquiv.piUnits.symm.continuous.comp
    (continuous_pi fun τ => continuous_subtype_val.comp (hα τ))
  have he : Continuous e.symm := by
    have : IsModuleTopology ℝ ((E →+* ℝ) → M) := isModuleTopologyOfFiniteDimensional
    exact IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  have hv : Continuous v := (he.units_map _).comp hU
  refine ⟨γ, (hv.prodMk continuous_const).subtype_mk _, ?_, ?_, fun _ => rfl⟩
  · apply Subtype.ext
    apply Prod.ext
    · apply Units.ext
      apply e.injective
      change e (e.symm (U 0 : (E →+* ℝ) → M)) = e 1
      rw [AlgEquiv.apply_symm_apply, map_one]
      funext τ
      change ((α τ 0).val : M) = 1
      rw [hα₀ τ]
      rfl
    · rfl
  · apply Subtype.ext
    apply Prod.ext
    · apply Units.ext
      apply e.injective
      change e (e.symm (U 1 : (E →+* ℝ) → M)) = e (g.1.1 : B)
      rw [AlgEquiv.apply_symm_apply]
      funext τ
      change ((α τ 1).val : M) = e (g.1.1 : B) τ
      rw [hα₁ τ]
      rfl
    · exact hg.symm

include C in
private theorem adjointComponent_eq_of_multiplier_eq (g h : G)
    (heq : multiplier σ g = multiplier σ h) :
    ConnectedComponents.mk (g : adjointQuotient σ) =
      ConnectedComponents.mk (h : adjointQuotient σ) := by
  have hker : multiplier σ (h⁻¹ * g) = 1 := by
    rw [map_mul, map_inv, heq, inv_mul_cancel]
  obtain ⟨γ, hγ, h₀, h₁, _⟩ := exists_multiplierOne_curve D C (h⁻¹ * g) hker
  let : Module.Finite ℚ A := D.finite_rat
  have hcont : Continuous fun t : ℝ => ((h * γ t : G) : adjointQuotient σ) :=
    QuotientGroup.continuous_mk.comp (continuous_const.mul hγ)
  apply ConnectedComponents.coe_eq_coe'.mpr
  apply (isConnected_range hcont).isPreconnected.subset_connectedComponent
  · exact ⟨0, by simp only [h₀, mul_one]⟩
  · exact ⟨1, by simp only [h₁, mul_inv_cancel_left]⟩

/-- The actual adjoint quotient in the real trace formula has finitely many
connected components and a positive component count. -/
def HarrisKottwitzComponentsStatement : Prop :=
  have := ‹IsScalarTower E F A›;
  Finite (ConnectedComponents (adjointQuotient σ)) ∧ 0 < componentCount σ

include C in
theorem harrisKottwitzComponents : HarrisKottwitzComponentsStatement D := by
  classical
  let q := QuotientGroup.mk' (Subgroup.center G)
  let component (g : G) := ConnectedComponents.mk (q g)
  let gneg : G := if h : ∃ g : G, multiplier σ g = -1 then h.choose else 1
  let representatives : Bool → ConnectedComponents (adjointQuotient σ) :=
    fun b => cond b (component gneg) (component 1)
  have hq (g : G) : q (normalized σ g).val = q g := by
    have hz : q (scalarPoint σ (scale σ g)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (scalarCentral σ (scale σ g)).property
    calc
      q (normalized σ g).val = q (scalarPoint σ (scale σ g)) * q (normalized σ g).val := by
        rw [hz, one_mul]
      _ = q g := by rw [← map_mul, scalarPoint_mul_normalized]
  have hsurj : Function.Surjective representatives := by
    intro c
    obtain ⟨δ, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective δ
    let g₁ := (normalized σ g).val
    have hsq : (multiplier σ g₁) ^ 2 = 1 := (normalized σ g).property
    have hsq' : (multiplier σ g₁ : ℝ) ^ 2 = 1 := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
        congrArg (fun r : ℝˣ => (r : ℝ)) hsq
    have hμ : multiplier σ g₁ = 1 ∨ multiplier σ g₁ = -1 := by
      rcases sq_eq_one_iff.mp hsq' with h | h
      · exact Or.inl (Units.ext h)
      · exact Or.inr (Units.ext h)
    rcases hμ with h | h
    · refine ⟨false, ?_⟩
      change component 1 = component g
      have h' : multiplier σ g₁ = multiplier σ 1 := by rw [map_one]; exact h
      exact (adjointComponent_eq_of_multiplier_eq D C g₁ 1 h').symm.trans
        (congrArg ConnectedComponents.mk (hq g))
    · refine ⟨true, ?_⟩
      change component gneg = component g
      have hn : ∃ g : G, multiplier σ g = -1 := ⟨g₁, h⟩
      have hgneg : multiplier σ gneg = -1 := by simp only [gneg, dif_pos hn, hn.choose_spec]
      exact (adjointComponent_eq_of_multiplier_eq D C g₁ gneg (h.trans hgneg.symm)).symm.trans
        (congrArg ConnectedComponents.mk (hq g))
  let : Finite (ConnectedComponents (adjointQuotient σ)) := Finite.of_surjective representatives hsurj
  exact ⟨inferInstance, Nat.card_pos⟩

end Langlands.Shimura.KottwitzReal
