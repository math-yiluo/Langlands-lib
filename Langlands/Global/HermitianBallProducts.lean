import Langlands.Global.HermitianBallSections
import Langlands.Global.OpenBallChart

/-! # Matching first variations of the two frame products -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
open Langlands.Shimura Module

namespace Langlands.Global.WeilSiegel
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
    (τ : AlgebraInvolution ℝ A) (a : A) (ha : τ a = a)
local notation "X" => (A × A × A)
local notation "U" => frameUnitary τ a
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (w : S →L[ℝ] A) (hw : ∀ z, τ (w z) = - w z)
    (u : S → frameLineGroup τ a)
local notation "E" => (S × A × A)
local notation "K" => (S × A × S)
local notation "Z" => (K × E)
open Filter
open scoped _root_.Topology

private local instance : TopologicalSpace (Module.End ℝ X) := moduleTopology ℝ _
private local instance : IsModuleTopology ℝ (Module.End ℝ X) := ⟨rfl⟩

/-- A product in inverse action coordinates, with stabilizer parameters first. -/
def frameBallProduct (t : U) (f : E → U) (k : K → U) (z : Z) : U :=
  (k z.1)⁻¹ * (t * f z.2)⁻¹

/-- Six entries of the three columns after undoing translation and inversion. -/
def frameBallEntries (t g : U) : X × X :=
  let m := (t⁻¹ * g⁻¹).val
  (((m (1,0,0)).1,(m (0,0,1)).1,(m (0,0,1)).2.1),
    ((m (0,1,0)).2.2,(m (0,1,0)).2.1,(m (0,1,0)).1))

private theorem continuous_entries [IsModuleTopology ℝ A] (t : U) : Continuous (frameBallEntries τ a t) := by
  have h (x : X) : Continuous fun g : U => (t⁻¹ * g⁻¹).val x :=
    (continuous_frameUnitary_eval τ a x).comp (continuous_const.mul continuous_inv)
  exact ((h (1,0,0)).fst.prodMk ((h (0,0,1)).fst.prodMk (h (0,0,1)).snd.fst)).prodMk
    ((h (0,1,0)).snd.snd.prodMk ((h (0,1,0)).snd.fst.prodMk (h (0,1,0)).fst))

variable (t : frameUnitary τ a)

omit [FiniteDimensional ℝ A] in
private theorem product_derivative {f : E → U} {k : K → U} {D : Z → X → X}
    (h : HasFrameVariation (fun z : Z => f z.2 * k z.1) D) :
    ∃ M : Z →L[ℝ] X × X,
      HasStrictFDerivAt (frameBallEntries τ a t ∘ frameBallProduct τ a t f k) M 0 ∧
      ∀ z, M z = (((D z (1,0,0)).1,(D z (0,0,1)).1,(D z (0,0,1)).2.1),
        ((D z (0,1,0)).2.2,(D z (0,1,0)).2.1,(D z (0,1,0)).1)) := by
  obtain ⟨d₁,h₁,e₁⟩ := h.eval (1,0,0)
  obtain ⟨d₂,h₂,e₂⟩ := h.eval (0,1,0)
  obtain ⟨d₃,h₃,e₃⟩ := h.eval (0,0,1)
  have hd := (h₁.fst.prodMk (h₃.fst.prodMk h₃.snd.fst)).prodMk
    (h₂.snd.snd.prodMk (h₂.snd.fst.prodMk h₂.fst))
  simp only [Function.comp_def,frameBallEntries,frameBallProduct,mul_inv_rev,inv_inv,
    mul_assoc,inv_mul_cancel_left]
  refine ⟨_,hd,fun z => ?_⟩
  simp only [ContinuousLinearMap.prod_apply,ContinuousLinearMap.comp_apply,
    e₁,e₂,e₃]
  rfl

variable [FiniteDimensional ℝ S] {u} {l : S →L[ℝ] A}

/-- Exchange the two skew and algebra pairs while retaining the final entries. -/
def frameBallPermutation (S A : Type) [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup A] [NormedSpace ℝ A] :
    ((S × A × S) × S × A × A) ≃L[ℝ] ((S × A × S) × S × A × A) where
  toFun z := ((z.2.1,z.2.2.1,z.1.2.2),z.1.1,z.1.2.1,z.2.2.2)
  invFun z := ((z.2.1,z.2.2.1,z.1.2.2),z.1.1,z.1.2.1,z.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ S] in
private theorem perm_norm (z : Z) : ‖frameBallPermutation S A z‖ = ‖z‖ := by
  change ‖((z.2.1,z.2.2.1,z.1.2.2),z.1.1,z.1.2.1,z.2.2.2)‖ = ‖z‖
  simp only [Prod.norm_def]
  ac_rfl

local notation "f₀" => frameNullSection τ a ha w hw
local notation "k₀" => frameNullParameters τ a ha w hw u
local notation "f₁" => frameUnitSection τ a ha u
local notation "k₁" => framePlaneParameters τ a ha w hw
local notation "R" => frameBallProduct τ a t

set_option maxHeartbeats 1200000 in
/-- A covering by the null product gives open charts for both products, with
one first-order norm in the isometry group. -/
theorem frameBallProduct_charts [IsModuleTopology ℝ A] (hu : IsFrameLineVariation τ a u l)
    (hi : Function.Injective w) (hl : Function.Injective l)
    (hn : map (R f₀ k₀) (𝓝 0) = 𝓝 (R f₀ k₀ 0)) :
    IsOpenBallChart (R f₀ k₀) ∧ IsOpenBallChart (R f₁ k₁) ∧
      ∃ p : U → Z, HasChartNorm (R f₀ k₀) p ∧ HasChartNorm (R f₁ k₁) p := by
  have h₀ := hasFrameVariation_nullSection τ a ha w hw
  have h₁ := hasFrameVariation_unitSection τ a ha hu
  have v₀ := hasFrameVariation_nullParameters τ a ha w hw hu
  have v₁ := hasFrameVariation_planeParameters τ a ha w hw
  let x := ContinuousLinearMap.snd ℝ K E
  let y := ContinuousLinearMap.fst ℝ K E
  obtain ⟨M,hM,eM⟩ := product_derivative τ a t ((h₀.comp x).mul (v₀.comp y))
  obtain ⟨N,hN,eN⟩ := product_derivative τ a t ((h₁.comp x).mul (v₁.comp y))
  have hm (z : Z) : M z = ((l z.1.1,z.1.2.1,w z.1.2.2),w z.2.1,z.2.2.1,z.2.2.2) := by
    rw [eM]
    simp [x,y]
  have hmn : N = M.comp (frameBallPermutation S A).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro z
    rw [eN,ContinuousLinearMap.comp_apply,hm]
    simp [x,y]
    exact ⟨⟨rfl,rfl,rfl⟩,rfl,rfl⟩
  have hinj : Function.Injective M := by
    rintro ⟨⟨r,p,s⟩,z,b,c⟩ ⟨⟨r',p',s'⟩,z',b',c'⟩ he
    simpa only [hm,Prod.mk.injEq,hi.eq_iff,hl.eq_iff] using he
  rw [hmn] at hN
  refine exists_common_ballCharts (continuous_entries τ a t) (frameBallPermutation S A)
    perm_norm hinj hM hN ?_ hn ?_
  · simp only [frameBallProduct,Prod.fst_zero,Prod.snd_zero,h₀.one,h₁.one,v₀.one,v₁.one]
  · exact (v₁.comp y).continuousAt.inv.mul
      (continuousAt_const.mul (h₁.comp x).continuousAt).inv

end Langlands.Global.WeilSiegel
