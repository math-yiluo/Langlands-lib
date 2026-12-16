import Langlands.Covering.KazhdanPatterson.KPLeviParabolicProduct
import Langlands.Representation.Tensor.FiniteProperties

/-! # Evaluation of a spherical vector in a tensor product -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

namespace Langlands.KazhdanPatterson.KPLeviPresentation
open FiniteTensor

variable {F G Z P : Type} [Field F] [ValuativeRel F]
  [Group G] [Group Z] [Group P] {r k : ℕ} {m : Fin k → ℕ} {B C : Fin k → Type}
  [∀ i, Group (B i)] [∀ i, Group (C i)]
  (M : CoverSphericalModel (ValuativeRel.valuation F) r G Z)
  (N : ∀ i, CoverSphericalModel (ValuativeRel.valuation F) (m i) (B i) (C i))
  (D : KPLeviPresentation G B P)
  {V : Type} [AddCommGroup V] [Module ℂ V]
  {W : Fin k → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  (τ : Representation ℂ G V) (ρ : ∀ i, Representation ℂ (B i) (W i))

/-- A compact block translation detects every coset outside the cell by a
nontrivial central character. The translating element may include a radical part. -/
def DetectsOutside : Prop :=
  ∀ g, g ∉ D.cell M → ∃ (p : P) (z : Z) (u : M.κ.range),
    D.j p * g = M.ζ z * (g * u.val) ∧ M.χ z ≠ 1 ∧ D.w p = 1 ∧
    ∀ i, D.b i p ∈ (N i).κ.range

/-- A weighted intertwining map to the tensor of the blocks, nonzero
on the chosen vector. -/
def HasTensorMap (x : V) : Prop :=
  ∃ T : V →ₗ[ℂ] PiTensorProduct ℂ W, T x ≠ 0 ∧ ∀ p v,
    T (τ (D.j p) v) = (D.w p : ℂ) • external ρ (fun i => D.b i p) (T v)

private def contract (L : ∀ i, Module.Dual ℂ (W i)) : Module.Dual ℂ (PiTensorProduct ℂ W) :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ).compLinearMap L)

private theorem contract_pure (L : ∀ i, Module.Dual ℂ (W i)) (y : ∀ i, W i) :
    contract L (PiTensorProduct.tprod ℂ y) = ∏ i, L i (y i) := by simp [contract]

private theorem contract_level (L : ∀ i, Module.Dual ℂ (W i)) (b : ∀ i, B i)
    (hl : ∀ i v, L i (ρ i (b i) v) = L i v) (t : PiTensorProduct ℂ W) :
    contract L (external ρ b t) = contract L t := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod a w => simp only [map_smul,external_tprod,contract_pure,hl]
  | add x y hx hy => simp only [map_add,hx,hy]

private theorem project_pure (y : ∀ i, W i) (L : ∀ i, Module.Dual ℂ (W i)) (t : PiTensorProduct ℂ W) :
    PiTensorProduct.map (fun i => (L i).smulRight (y i)) t =
      contract L t • PiTensorProduct.tprod ℂ y := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod a w =>
    simp only [map_smul, PiTensorProduct.map_tprod,LinearMap.smulRight_apply, contract_pure]
    rw [MultilinearMap.map_smul_univ,smul_eq_mul,mul_smul]
  | add x y hx hy => simp only [map_add,hx,hy,add_smul]

variable {M N D τ ρ} [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {d : (Σ i, Fin (m i + 1)) ≃ Fin (r+1)}

private theorem tensor_line (hc : D.Compatible M N d)
    (x : V) (hx : x ∈ fixedVectors τ M.κ.range)
    (T : V →ₗ[ℂ] PiTensorProduct ℂ W) (hT : ∀ p v,
      T (τ (D.j p) v) = (D.w p : ℂ) • external ρ (fun i => D.b i p) (T v))
    (y : ∀ i, W i) (L : ∀ i, Module.Dual ℂ (W i))
    (hy : ∀ i w, w ∈ fixedVectors (ρ i) (N i).κ.range → L i w • y i = w) :
    T x = contract L (T x) • PiTensorProduct.tprod ℂ y := by
  rw [← project_pure]
  symm
  refine map_eq_of_forall_fixed (A := fun i => (N i).κ.range) (fun i a => ρ i a.val)
    _ (fun i w hw => hy i w (fun a => hw a)) _ ?_
  intro i u
  rw [← external_mulSingle]
  obtain ⟨p,hp,hw,hb,ho⟩ := hc.block i u
  have he : (fun l => D.b l p) = Pi.mulSingle i u.val := by
    funext l
    by_cases h : l = i
    · subst l; simp [hb]
    · rw [Pi.mulSingle_eq_of_ne h,ho l h]
  have hh := hT p x
  rw [show τ (D.j p) x = x from hx ⟨_,hp⟩,hw,Units.val_one,one_smul,he] at hh
  exact hh.symm

/-- Contracting the tensor evaluation with invariant block functionals
produces the scalar product formula and support on the cell. -/
theorem HasTensorMap.isProduct (hc : D.Compatible M N d) (hd : D.DetectsOutside M N)
    (hz : ∀ a v, τ (M.ζ a) v = (M.χ a : ℂ) • v)
    (x : V) (hx : x ∈ fixedVectors τ M.κ.range) (ht : D.HasTensorMap τ ρ x)
    (y : ∀ i, W i) (L : ∀ i, Module.Dual ℂ (W i))
    (hy : ∀ i w, w ∈ fixedVectors (ρ i) (N i).κ.range → L i w • y i = w)
    (hl : ∀ i (u : (N i).κ.range) v, L i (ρ i u.val v) = L i v) :
    ∃ Q : Module.Dual ℂ V, Q x = 1 ∧ D.IsProduct M (fun g => Q (τ g x))
      (fun i g => L i (ρ i g (y i))) := by
  obtain ⟨T,ht,hT⟩ := ht
  have he := tensor_line hc x hx T hT y L hy
  have hn : contract L (T x) ≠ 0 := by
    intro h
    rw [h,zero_smul] at he
    exact ht he
  let Q : Module.Dual ℂ V := (contract L (T x))⁻¹ • ((contract L).comp T)
  have hQ (v) : Q v = (contract L (T x))⁻¹ * contract L (T v) := rfl
  have hu (u : M.κ.range) : τ u.val x = x := hx u
  refine ⟨Q,by rw [hQ,inv_mul_cancel₀ hn],?_,?_⟩
  · intro p u
    dsimp only
    have hact := congrArg (external ρ (fun i => D.b i p)) he
    rw [map_smul,external_tprod] at hact
    rw [map_mul,Module.End.mul_apply,hu u,hQ,hT,hact,map_smul,map_smul,contract_pure]
    simp only [smul_eq_mul]
    field_simp
  · intro g hg
    obtain ⟨p,z,u,hp,hz',hw,hb⟩ := hd g hg
    have hh : Q (τ (D.j p * g) x) = Q (τ g x) := by
      rw [map_mul,Module.End.mul_apply,hQ,hT,hw,Units.val_one,one_smul,
        contract_level ρ L _ (fun i => hl i ⟨_,hb i⟩),← hQ]
    rw [hp,map_mul,Module.End.mul_apply,hz,map_mul,Module.End.mul_apply,hu u,map_smul,
      smul_eq_mul] at hh
    exact (mul_eq_zero.mp (show ((M.χ z : ℂ) - 1) * Q (τ g x) = 0 by
      rw [sub_mul,hh,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr fun h => hz' (Units.ext h))

end Langlands.KazhdanPatterson.KPLeviPresentation
