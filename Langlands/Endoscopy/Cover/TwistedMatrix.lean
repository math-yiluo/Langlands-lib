import Langlands.Endoscopy.Cover.CommonCenter
import Langlands.Endoscopy.Cover.PinnedCover
import Langlands.Endoscopy.Cover.ActionChange

/-! # The matrix L-embedding for a covered ambient group -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open Generic Parameter CoveredLGroup Multiplicative
open scoped SemidirectProduct

universe u

section

variable {Γ Y M N : Type u} [Group Γ] [TopologicalSpace Γ]
  [AddCommGroup Y] [AddCommGroup M] [AddCommGroup N]
  {ρ ρ' : Representation ℤ Γ Y} {υ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
  {B : MatrixLGroup Γ} {L : Subgroup (ComplexGL B.n × Γ)}
  {hL : _root_.IsConnected ((fun a => (a, (1 : Γ))) ⁻¹' (L : Set (ComplexGL B.n × Γ)))}
  {s : Γ → ComplexGL B.n} {hs : ∀ w, (s w,w) ∈ L}
  {θ : Γ →* MulAut B.dual} {A : DualExtension τ (ContinuousMonoidHom.id Γ) (splitDualRow θ)}
  {E : DualExtension υ (ContinuousMonoidHom.id Γ) (matrixRow ⟨B.n,L,hL⟩ hs)}
  {i : τ.IntertwiningMap υ} {t t' : TwoCocycle τ} {z z' : TwoCocycle υ}

/-- Formula (3.2.1) in the underlying matrix coordinates. -/
def IsTwistedMatrixMap (j : DualPoints Y →* ComplexGL B.n) (m : Γ → ComplexGL B.n)
    (x : Γ → DualPoints Y) {r : TwoCocycle τ} (ξ : CoveredLGroup A r →ₜ* CoveredLGroup E z) : Prop :=
  ∀ a, (ξ a).val.val = (a.val.left.val * (j (x a.val.right))⁻¹ * m a.val.right, a.val.right)

/-- Compare the embeddings for two choices of both lifts, by the product
cochain on the source and the ambient cochain on the target. -/
def TwistedMatrixChange (g : ρ.IntertwiningMap υ) (h : ρ'.IntertwiningMap τ)
    (x l x' l' : Γ → DualPoints Y)
    (ξ : CoveredLGroup A (addCentralTwist i t z) →ₜ* CoveredLGroup E z)
    (ξ' : CoveredLGroup A (addCentralTwist i t' z') →ₜ* CoveredLGroup E z') : Prop :=
  ∃ (c : C(Γ, AnalyticDual τ)) (d : C(Γ, AnalyticDual υ)),
    (∀ w, adjointMap h (AnalyticDual.character τ (c w)) = (x w)⁻¹ * x' w) ∧
    (∀ w, adjointMap g (AnalyticDual.character υ (d w)) = (l w)⁻¹ * l' w) ∧
    IsTransition (.id Γ) t t' c ∧ IsTransition (.id Γ) z z' d ∧
    let p := addCentralTwist i t z
    let p' := addCentralTwist i t' z'
    let k := productTransition i c d
    IsTransition (.id Γ) p p' k ∧
    ∃ (T : CoveredLGroup A p ≃ₜ* CoveredLGroup A p') (U : CoveredLGroup E z ≃ₜ* CoveredLGroup E z'),
      (∀ a, (T a).val = κ A (k (projection A p a)) * a.val) ∧
      (∀ b, (U b).val = κ E (d (projection E z b)) * b.val) ∧
      ∀ a, ξ' (T a) = U (ξ a)

end

/-- Product labels, central factors, exact image and simultaneous lift
changes in the matrix model of §3.2. -/
def TwistedMatrixStatement : Prop :=
  ∀ {Γ Y M N V W I : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [AddCommGroup Y] [AddCommGroup M] [AddCommGroup N] [AddCommGroup V] [AddCommGroup W]
    {ρ ρ' : Representation ℤ Γ Y} {υ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
    {α : Representation ℤ Γ V} {β : Representation ℤ Γ W}
    (f : α.IntertwiningMap ρ) (b : β.IntertwiningMap ρ')
    (g : ρ.IntertwiningMap υ) (h : ρ'.IntertwiningMap τ)
    (B : MatrixLGroup Γ) (L : Subgroup (ComplexGL B.n × Γ))
    (hL : _root_.IsConnected ((fun a => (a, (1 : Γ))) ⁻¹' (L : Set (ComplexGL B.n × Γ))))
    (s : Γ → ComplexGL B.n) (hs : ∀ w, (s w,w) ∈ L)
    (E : DualExtension υ (ContinuousMonoidHom.id Γ) (matrixRow ⟨B.n,L,hL⟩ hs))
    (j : DualPoints Y →* ComplexGL B.n) (m : Γ → ComplexGL B.n)
    (π : Γ →* Equiv.Perm I) (U : I → ℂ → ComplexGL B.n) (a : HyperCocycle b),
    IsLocallyConstant ρ → IsLocallyConstant ρ' → Function.Injective f.toLinearMap →
    Function.Surjective g.toLinearMap → Function.Surjective h.toLinearMap →
    LinearMap.ker g.toLinearMap = LinearMap.range f.toLinearMap →
    LinearMap.ker h.toLinearMap = LinearMap.range b.toLinearMap →
    B.group ≤ L → Function.Injective j →
    (∀ w y, m w * j y * (m w)⁻¹ = j (dualAct ρ' w y)) →
    (∀ z, (E.center z).val = j (adjointMap g (AnalyticDual.character υ z))) →
    a ^ 2 = 1 → HasLabelLMap h π B L j m U a →
    ∃ (θ : Γ →* MulAut B.dual) (A : DualExtension τ (ContinuousMonoidHom.id Γ) (splitDualRow θ))
      (i : τ.IntertwiningMap υ) (R : HyperCocycle f →ₜ* HyperCocycle b),
      IsTopologicalGroup (B.dual ⋊[θ] Γ) ∧ (∀ t, Law A t) ∧ (∀ z, Law E z) ∧
      (∀ z, (A.center z).val = j (adjointMap h (AnalyticDual.character τ z))) ∧
      (∀ y, i (h y) = g y) ∧ TransportsPairs f b R ∧
      (∃ (hj : ∀ y, j y ∈ B.dual) (hm : ∀ w, (m w,w) ∈ B.group),
        (∀ w y, θ w (matrixTorus B hj y) = matrixTorus B hj (dualAct ρ' w y)) ∧
        ∀ x, IsAdjointLift a x →
          (∀ w, (matrixRow B hm).conjAct (matrixSection B hj hm x w) = θ w) ∧
          RootMultiplier U π (fun w => (j (x w))⁻¹ * m w) 1) ∧
      (∃ x, IsAdjointLift a x) ∧
      ∀ (n : ℕ) [NeZero n] (p : HyperCocycle f) (hp : p ^ n = 1),
        (∃ hq : (a * R p) ^ Nat.lcm n 2 = 1, ∀ k,
          (hyperCharacter b (a * R p) hq k : ℂˣ) =
            Circle.toUnits (k a) * (hyperCharacter f p hp (PontryaginDual.map R k) : ℂˣ)) ∧
        (∃ l, IsAdjointLift p l) ∧
        ∀ x l, IsAdjointLift a x → IsAdjointLift p l →
          IsAdjointLift (a * R p) (x * l) ∧ (∃! t, IsCentralFactor h a x t) ∧
          (∃! z, IsCentralFactor g p l z) ∧
          ∀ t z, IsCentralFactor h a x t → IsCentralFactor g p l z →
            let r := addCentralTwist i t z
            IsCentralFactor h (a * R p) (x * l) r ∧
            (∃! ξ : CoveredLGroup A r →ₜ* CoveredLGroup E z, IsTwistedMatrixMap j m x ξ) ∧
            ∀ ξ : CoveredLGroup A r →ₜ* CoveredLGroup E z, IsTwistedMatrixMap j m x ξ →
              Topology.IsEmbedding ξ ∧ (∀ y, projection E z (ξ y) = projection A r y) ∧
              (∀ d, (ξ (inl A r d)).val.val = (d.val,1)) ∧
              (∀ y, y ∈ ξ.toMonoidHom.range ↔ y.val.val ∈ B.group) ∧
              ∀ x' l', IsAdjointLift a x' → IsAdjointLift p l' →
                ∀ t' z', IsCentralFactor h a x' t' → IsCentralFactor g p l' z' →
                ∀ ξ' : CoveredLGroup A (addCentralTwist i t' z') →ₜ* CoveredLGroup E z',
                  IsTwistedMatrixMap j m x' ξ' → TwistedMatrixChange g h x l x' l' ξ ξ'

end Langlands.Endoscopy.Cover
