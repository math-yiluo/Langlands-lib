import Langlands.Endoscopy.ECR.TwistedExtension
import Langlands.Representation.Smooth.Factorization.MultiplicityDefinitions

/-! # The twisted action on the multiplicity space of the two outer factors -/

noncomputable section
namespace Langlands.Endoscopy.ECR.TwistedExtension
open ProductFactorization
open scoped TensorProduct
universe a b c u v

variable {G : Type a} {H : Type b} {K : Type c} [Group G] [Group H] [Group K]
    {V : Type u} [AddCommGroup V] [Module ℂ V] {S : Type v} [AddCommGroup S] [Module ℂ S]
    {θ : MulAut G} {α : MulAut H} {β : MulAut K}

/-- Pull an extension back to coordinates compatible with the automorphisms. -/
def pullback {π : Representation ℂ G V} (T : TwistedExtension θ π) (j : H →* G)
    (hj : ∀ h, θ (j h) = j (α h)) : TwistedExtension α (π.comp j) where
  op := T.op
  involutive := T.involutive
  intertwine h v := by
    change T.op (π (j h) v) = π (j (α h)) (T.op v)
    rw [T.intertwine, hj]

/-- Exchange the first and last factors, applying the pinned twist from the
last to the first and its inverse in the other direction. -/
def exchange (α : MulAut H) : MulAut (H × H) :=
  MulEquiv.prodComm.trans (MulEquiv.prodCongr α α.symm)

theorem exchange_involutive (α : MulAut H) : Function.Involutive (exchange α) := by
  rintro ⟨a,b⟩
  exact Prod.ext (α.apply_symm_apply a) (α.symm_apply_apply b)

/-- Tensor the selected representation with its twist on the other copy. -/
abbrev outer (α : MulAut H) (τ : Representation ℂ H S) :=
  Representation.tprod (τ.comp (MonoidHom.fst H H))
    ((τ.comp α.toMonoidHom).comp (MonoidHom.snd H H))

def flip (α : MulAut H) (τ : Representation ℂ H S) : TwistedExtension (exchange α) (outer α τ) where
  op := TensorProduct.comm ℂ S S
  involutive x := (TensorProduct.comm ℂ S S).symm_apply_apply x
  intertwine := by
    rintro ⟨a,b⟩ x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | tmul x y =>
      change TensorProduct.comm ℂ S S (TensorProduct.map (τ a) (τ (α b)) (x ⊗ₜ[ℂ] y)) =
        TensorProduct.map (τ (α b)) (τ (α (α.symm a))) (TensorProduct.comm ℂ S S (x ⊗ₜ[ℂ] y))
      rw [TensorProduct.map_tmul, TensorProduct.comm_tmul, TensorProduct.comm_tmul,
        TensorProduct.map_tmul, α.apply_symm_apply]

variable {ρ : Representation ℂ (H × K) V} {σ : Representation ℂ H S}
    (T : TwistedExtension (MulEquiv.prodCongr α β) ρ) (A : TwistedExtension α σ)

/-- The involution on intertwiners is given by pre- and postcomposition. -/
def multOp : Module.End ℂ (σ.IntertwiningMap (ρ.comp (MonoidHom.inl H K))) where
  toFun f := {
    toLinearMap := T.op.toLinearMap ∘ₗ f.toLinearMap ∘ₗ A.op.toLinearMap
    isIntertwining' h := by
      apply LinearMap.ext
      intro s
      change T.op (f (A.op (σ h s))) = ρ (h,1) (T.op (f (A.op s)))
      apply T.op.injective
      rw [T.involutive, T.intertwine, T.involutive, A.intertwine,
        Representation.IntertwiningMap.isIntertwining]
      change ρ (α h, 1) (f (A.op s)) = ρ (α h, β 1) (f (A.op s))
      rw [map_one] }
  map_add' f g := by
    ext s
    exact map_add T.op (f (A.op s)) (g (A.op s))
  map_smul' c f := by
    ext s
    exact map_smul T.op c (f (A.op s))

theorem multOp_involutive : Function.Involutive (T.multOp A) := by
  intro f
  ext s
  change T.op (T.op (f (A.op (A.op s)))) = f s
  rw [T.involutive, A.involutive]

/-- The second factor acts on the multiplicity space for the first. -/
def middle : TwistedExtension β (multiplicityRepresentation ρ σ) where
  op := LinearEquiv.ofInvolutive (T.multOp A) (T.multOp_involutive A)
  involutive := T.multOp_involutive A
  intertwine := by
    intro k f
    ext s
    change T.op (ρ (1,k) (f (A.op s))) = ρ (1,β k) (T.op (f (A.op s)))
    rw [T.intertwine]
    change ρ (α 1, β k) _ = _
    rw [map_one]

@[simp] theorem middle_apply (f : σ.IntertwiningMap (ρ.comp (MonoidHom.inl H K))) (s : S) :
    (T.middle A).op f s = T.op (f (A.op s)) := rfl

/-- Tensor evaluation intertwines the extended actions. -/
theorem middle_evaluation (x : S ⊗[ℂ] (σ.IntertwiningMap (ρ.comp (MonoidHom.inl H K)))) :
    multiplicityEvaluation ρ σ (TensorProduct.congr A.op (T.middle A).op x) =
      T.op (multiplicityEvaluation ρ σ x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s f => rw [TensorProduct.congr_tmul, multiplicityEvaluation_tmul, middle_apply,
      A.involutive, multiplicityEvaluation_tmul]

end Langlands.Endoscopy.ECR.TwistedExtension
