import Langlands.Endoscopy.Tempered.SignedLeviNaturalityStatement
import Langlands.Endoscopy.Tempered.ResidualNaturalityProof
import Langlands.Endoscopy.Classification.LeviSignedTraceProof
import Langlands.Representation.Tensor.ProductFunctionals

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable
open Induction.BinaryTensor FiniteTensor HarmonicAnalysis
open scoped TensorProduct

universe u v w i g r o a

section
variable {G H V W X Y : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

private theorem naturalMapLeft (π : Representation ℂ G V) (τ : Representation ℂ G W)
    (A : Module.End ℂ V) (B : Module.End ℂ W)
    (hn : ∀ p : π.IntertwiningMap τ, p.toLinearMap ∘ₗ A = B ∘ₗ p.toLinearMap)
    (f : V ⊗[ℂ] X →ₗ[ℂ] W ⊗[ℂ] Y)
    (hf : ∀ g x y, f (π g x ⊗ₜ[ℂ] y) = TensorProduct.map (τ g) LinearMap.id (f (x ⊗ₜ[ℂ] y)))
    (x : V) (y : X) :
    f (A x ⊗ₜ[ℂ] y) = TensorProduct.map B LinearMap.id (f (x ⊗ₜ[ℂ] y)) := by
  apply sub_eq_zero.mp
  apply eq_zero_of_contractRight
  intro μ
  rw [map_sub, sub_eq_zero, contractRight_map]
  let p : π.IntertwiningMap τ :=
    { toLinearMap := contractRight μ ∘ₗ f ∘ₗ (TensorProduct.mk ℂ V X).flip y
      isIntertwining' := fun g => LinearMap.ext fun b => by
        change contractRight μ (f (π g b ⊗ₜ[ℂ] y)) = τ g (contractRight μ (f (b ⊗ₜ[ℂ] y)))
        rw [hf, contractRight_map] }
  exact LinearMap.congr_fun (hn p) x

private theorem swapMap (B : Module.End ℂ Y) (v : W ⊗[ℂ] Y) :
    (TensorProduct.comm ℂ W Y) (TensorProduct.map LinearMap.id B v) =
      TensorProduct.map B LinearMap.id ((TensorProduct.comm ℂ W Y) v) := by
  induction v using TensorProduct.inductionOn with
  | tmul w y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem naturalProduct [TopologicalSpace G]
    (π : Representation ℂ G V) (ha : IsAdmissible π) (hi : π.IsIrreducible)
    (ρ : Representation ℂ H X) (σ : Representation ℂ H Y) (N : Subgroup H)
    (A : Module.End ℂ V) (B : Module.End ℂ X) (C : Module.End ℂ Y)
    (hn : ∀ p : Representation.IntertwiningMap (ρ.comp N.subtype) (σ.comp N.subtype),
      p.toLinearMap ∘ₗ B = C ∘ₗ p.toLinearMap)
    (f : V ⊗[ℂ] X →ₗ[ℂ] V ⊗[ℂ] Y)
    (hf : ∀ g ∈ (⊤ : Subgroup G).prod N, ∀ x,
      f (Induction.BinaryTensor.external π ρ g x) = Induction.BinaryTensor.external π σ g (f x)) :
    f ∘ₗ TensorProduct.map A B = TensorProduct.map A C ∘ₗ f := by
  have hπ (p : π.IntertwiningMap π) : p.toLinearMap ∘ₗ A = A ∘ₗ p.toLinearMap := by
    obtain ⟨z, hz, _⟩ := admissibleSchur_scalarEndomorphism π ha hi p
    rw [hz]
    exact LinearMap.ext fun x => (map_smul A z x).symm
  have hl := naturalMapLeft π π A A hπ f (fun g x y => by
    have e := hf (g, 1) ⟨Subgroup.mem_top _, N.one_mem⟩ (x ⊗ₜ[ℂ] y)
    change f (π g x ⊗ₜ[ℂ] ρ 1 y) = TensorProduct.map (π g) (σ 1) (f (x ⊗ₜ[ℂ] y)) at e
    rw [map_one, map_one, Module.End.one_apply] at e
    exact e)
  let F := (TensorProduct.comm ℂ V Y).toLinearMap ∘ₗ f ∘ₗ (TensorProduct.comm ℂ X V).toLinearMap
  have hr := naturalMapLeft (ρ.comp N.subtype) (σ.comp N.subtype) B C hn F (fun h y x => by
    have e := hf (1, h.val) ⟨Subgroup.mem_top _, h.property⟩ (x ⊗ₜ[ℂ] y)
    change f (π 1 x ⊗ₜ[ℂ] ρ h.val y) = TensorProduct.map (π 1) (σ h.val) (f (x ⊗ₜ[ℂ] y)) at e
    rw [map_one, Module.End.one_apply] at e
    simp only [F, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul]
    rw [show (ρ.comp N.subtype) h = ρ h.val from rfl, e]
    exact swapMap (σ h.val) _)
  apply TensorProduct.ext'
  intro x y
  have he : f (x ⊗ₜ[ℂ] B y) = TensorProduct.map LinearMap.id C (f (x ⊗ₜ[ℂ] y)) := by
    apply (TensorProduct.comm ℂ V Y).injective
    rw [swapMap]
    simpa only [F, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul] using hr y x
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, hl, he]
  exact LinearMap.congr_fun (show TensorProduct.map A LinearMap.id ∘ₗ TensorProduct.map LinearMap.id C =
      TensorProduct.map A C from TensorProduct.ext' fun v w => rfl) _

private theorem shiftExists (π : Representation ℂ G V) (θ : G ≃* G) (e : G)
    (A : Representation.Equiv (π.comp θ.symm.toMonoidHom) π) :
    ∃ B : Extension (θ.trans (MulAut.conj e)) π, B.toLinearMap = (π e).comp A.toLinearMap := by
  let E : V ≃ₗ[ℂ] V := { π e with
    invFun := π e⁻¹
    left_inv := fun v => (π.inv_self_apply e v)
    right_inv := fun v => (π.self_inv_apply e v) }
  refine ⟨Representation.Equiv.mk (A.toLinearEquiv.trans E) (fun m => ?_), rfl⟩
  ext z
  have h := LinearMap.congr_fun (A.isIntertwining' (θ m)) z
  change A.toLinearMap (π (θ.symm (θ m)) z) = π (θ m) (A.toLinearMap z) at h
  rw [θ.symm_apply_apply] at h
  change π e (A.toLinearMap (π m z)) = π (e * θ m * e⁻¹) (π e (A.toLinearMap z))
  rw [h, ← Module.End.mul_apply, ← Module.End.mul_apply (π (e * θ m * e⁻¹)) (π e),
    ← map_mul, ← map_mul, inv_mul_cancel_right]

end

set_option maxHeartbeats 1600000 in
theorem signedLeviNaturality : SignedLeviNaturalityStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ K B D R x p U z ε P hp hc hs H τ θ
  have hn := residualNaturality B p.residual hp z.s₀ ε hc
  have he (k : P.Occ) : ∃ A : Extension θ (τ k),
      A.toLinearMap = R.shifted p z.toWeyl z.s₀ ε (P.toSupport k) :=
    shiftExists (τ k) (R.lift p z.toWeyl).act.toMulEquiv (1, ε)
      (R.extension p z.toWeyl ((B.P p.residual).family.centralRelations.mkQ z.s₀) (P.toSupport k))
  choose A hA using he
  refine ⟨A, hA, ?_⟩
  let T := (U.signed z.toWeyl).toLinearMap
  let C := fun k => B.sign p.residual k z.s₀ •
    ((B.group p.residual).model (P.toSupport k).val).representation ε
  have ht (k : P.Occ) : (A k).toLinearMap = TensorProduct.map T (C k) := by
    rw [hA]
    unfold Transfers.Operators.shifted
    rw [show (R.extension p _ _ (P.toSupport k)).toLinearMap = _ from hs k]
    apply TensorProduct.ext'
    intro b y
    simp only [T, C, TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
      GeneralLinear.inducing, GeneralLinear.Twists.levi, LinearEquiv.coe_coe,
      TensorProduct.congr_tmul, Induction.BinaryTensor.external_tmul, map_one,
      Module.End.one_apply, LinearEquiv.refl_apply, TensorProduct.tmul_smul]
  intro j k f hf
  rw [ht, ht]
  exact naturalProduct (R.linear.product p) (R.linear.product_admissible p)
    (R.linear.product_simple p) (packetRep B p.residual j) (packetRep B p.residual k)
    (residualGroup B p.residual) T (C j) (C k) (hn j k) f hf

end Langlands.Endoscopy.Tempered
