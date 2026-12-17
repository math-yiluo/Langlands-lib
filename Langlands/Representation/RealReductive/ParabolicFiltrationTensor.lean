import Langlands.Representation.RealReductive.ParabolicCoefficientFiltration

/-! # Tensoring a parabolic filtration by a normalized inducing coefficient -/

noncomputable section
set_option autoImplicit false
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open scoped TensorProduct
namespace Langlands.RealReductive.ParabolicPair
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w t

section Linear
variable {V E F : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F]

private theorem left_coord {κ : Type*} [DecidableEq κ] (b : Module.Basis κ ℂ V)
    (g : E →ₗ[ℂ] F) (x : V ⊗[ℂ] E) (k : κ) :
    TensorProduct.equivFinsuppOfBasisLeft b (g.lTensor V x) k =
      g (TensorProduct.equivFinsuppOfBasisLeft b x k) := by
  induction x using TensorProduct.inductionOn with
  | tmul v e => simp only [LinearMap.lTensor_tmul,
      TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, map_smul]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

private theorem tensor_induction_in_kernels {ι : Type*} {W : ι → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] (f : ∀ i, E →ₗ[ℂ] W i) (s : ι → Prop)
    (x : V ⊗[ℂ] E) (hx : ∀ i, s i → (f i).lTensor V x = 0)
    (motive : V ⊗[ℂ] E → Prop) (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (tmul : ∀ v e, (∀ i, s i → f i e = 0) → motive (v ⊗ₜ[ℂ] e)) : motive x := by
  classical
  let b := Module.Free.chooseBasis ℂ V
  let c := TensorProduct.equivFinsuppOfBasisLeft b x
  have hc (k) (i) (hi : s i) : f i (c k) = 0 := by
    rw [show f i (c k) = _ from (left_coord b (f i) x k).symm, hx i hi, map_zero]
    rfl
  have he : ∑ k ∈ c.support, b k ⊗ₜ[ℂ] c k = x := by
    simpa only [c, TensorProduct.equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum] using
      (TensorProduct.equivFinsuppOfBasisLeft b).symm_apply_apply x
  rw [← he]
  exact Finset.sum_induction _ _ add zero fun k _ => tmul _ _ (hc k)

end Linear

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} (P : ParabolicPair R)

private theorem levi_one (γ a) (h : P.zeroLevi.harishChandraPair.IsTangent γ a) : γ 0 = 1 :=
  (show P.zeroLevi.IsPairTangent _ _ from h).1

/-- Tensoring two normalized coefficients adds the two shifted split actions.
Writing the answer in normalized form leaves one extra copy of the half sum. -/
theorem realParabolicCoefficientLie_tensor
    (B C : ModuleRep.{v,u,w} P.zeroLevi.harishChandraPair) (ν μ : P.ComplexDual)
    (a : P.complexParabolicLie) (x : B.Space) (y : C.Space) :
    P.realParabolicCoefficientLie (B.tensorProduct C (levi_one P))
      (ν + μ + ComplexDual.ofReal P P.rho) a (x ⊗ₜ[ℂ] y) =
    P.realParabolicCoefficientLie B ν a x ⊗ₜ[ℂ] y +
      x ⊗ₜ[ℂ] P.realParabolicCoefficientLie C μ a y := by
  let S : Submodule ℂ P.complexParabolicLie := {
    carrier := {b | P.realParabolicCoefficientLie (B.tensorProduct C (levi_one P))
      (ν + μ + ComplexDual.ofReal P P.rho) b (x ⊗ₜ[ℂ] y) =
      P.realParabolicCoefficientLie B ν b x ⊗ₜ[ℂ] y +
      x ⊗ₜ[ℂ] P.realParabolicCoefficientLie C μ b y}
    zero_mem' := by simp
    add_mem' := by
      intro b c hb hc
      simp only [Set.mem_ofPred_eq, map_add, LinearMap.add_apply, TensorProduct.add_tmul,
        TensorProduct.tmul_add] at hb hc ⊢
      rw [hb, hc, add_add_add_comm]
    smul_mem' := by
      intro z b hb
      simp only [Set.mem_ofPred_eq, map_smul, LinearMap.smul_apply] at hb ⊢
      rw [hb, smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul] }
  refine P.complexParabolicLie_le_of_directions S ?_ ?_ ?_ a
  · intro X
    refine (P.realParabolicCoefficientLie_zeroLevi (B.tensorProduct C (levi_one P))
      (ν + μ + ComplexDual.ofReal P P.rho) X (x ⊗ₜ[ℂ] y)).trans ?_
    rw [realParabolicCoefficientLie_zeroLevi, realParabolicCoefficientLie_zeroLevi]
    rfl
  · intro H
    refine (P.realParabolicCoefficientLie_split (B.tensorProduct C (levi_one P))
      (ν + μ + ComplexDual.ofReal P P.rho) H (x ⊗ₜ[ℂ] y)).trans ?_
    rw [realParabolicCoefficientLie_split, realParabolicCoefficientLie_split,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul]
    change (ν H + μ H + (P.rho H : ℂ) + (P.rho H : ℂ)) • (x ⊗ₜ[ℂ] y) = _
    rw [add_assoc (ν H + μ H), add_add_add_comm]
  · intro N hN
    refine (P.realParabolicCoefficientLie_nil (B.tensorProduct C (levi_one P))
      (ν + μ + ComplexDual.ofReal P P.rho) N hN (x ⊗ₜ[ℂ] y)).trans ?_
    simp [realParabolicCoefficientLie_nil]

namespace CoefficientFiltration
variable {P} {W : ModuleRep.{v,u,w} P.realParabolicPair} {ι : Type t}
  (D : P.CoefficientFiltration W ι) (B : ModuleRep.{v,u,w} P.zeroLevi.harishChandraPair)
  (ν : P.ComplexDual)

/-- Tensor every layer on the left by the inducing zero Levi module. -/
def tensorLeft : P.CoefficientFiltration
    ((P.realParabolicCoefficient B ν).tensorProduct W P.realParabolicTangent_one) ι where
  height := D.height
  parameter i := ν + D.parameter i + ComplexDual.ofReal P P.rho
  layer i := B.tensorProduct (D.layer i) (levi_one P)
  proj i := (D.proj i).lTensor B.Space
  separates := by
    intro x hx
    refine tensor_induction_in_kernels D.proj (fun _ => True) x (fun i _ => hx i)
      (fun z => z = 0) rfl (fun x y hx hy => by rw [hx, hy, zero_add]) ?_
    intro b y hy
    rw [D.separates y (fun i => hy i trivial), TensorProduct.tmul_zero]
  compact := by
    intro i x hx k
    let T := tensorKRepresentation B.groupAction W.groupAction k
    let S := tensorKRepresentation B.groupAction (D.layer i).groupAction k
    let q := (D.proj i).lTensor B.Space
    refine tensor_induction_in_kernels D.proj (fun j => D.height j < D.height i) x hx
      (fun z => q (T z) = S (q z)) (by simp) (fun x y h g => by rw [map_add, map_add, h, g, map_add, map_add]) ?_
    intro b y hy
    simp only [q, T, S, tensorKRepresentation_tmul, LinearMap.lTensor_tmul, D.compact i y hy]
  lie := by
    intro i x hx a
    let T := tensorLieAction (P.realParabolicCoefficientLie B ν) W.lieAction a
    let S := P.realParabolicCoefficientLie (B.tensorProduct (D.layer i) (levi_one P))
      (ν + D.parameter i + ComplexDual.ofReal P P.rho) a
    let q := (D.proj i).lTensor B.Space
    refine tensor_induction_in_kernels D.proj (fun j => D.height j < D.height i) x hx
      (fun z => q (T z) = S (q z)) (by simp) (fun x y h g => by rw [map_add, map_add, h, g, map_add, map_add]) ?_
    intro b y hy
    simp only [q, T, S, tensorLieAction_tmul, map_add, LinearMap.lTensor_tmul,
      D.lie i y hy]
    exact (P.realParabolicCoefficientLie_tensor B (D.layer i) ν (D.parameter i) a b (D.proj i y)).symm

/-- If all vectors on a layer lift from the corresponding level then every
vector on its tensor with the inducing coefficient also lifts. -/
theorem tensorLeft_lift (i : ι) (h : ∀ y, ∃ x ∈ D.level i, D.proj i x = y)
    (y : B.Space ⊗[ℂ] (D.layer i).Space) :
    ∃ x ∈ (D.tensorLeft B ν).level i, (D.proj i).lTensor B.Space x = y := by
  induction y using TensorProduct.inductionOn with
  | tmul b y =>
    obtain ⟨z, hz, rfl⟩ := h y
    refine ⟨b ⊗ₜ[ℂ] z, ?_, LinearMap.lTensor_tmul _ _ _ _⟩
    intro j hj
    change (D.proj j).lTensor B.Space (b ⊗ₜ[ℂ] z) = 0
    rw [LinearMap.lTensor_tmul, hz j hj, TensorProduct.tmul_zero]
  | add x y hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, Submodule.add_mem _ ha hb, map_add _ _ _⟩

end CoefficientFiltration
end Langlands.RealReductive.ParabolicPair
