import Langlands.Endoscopy.PinnedTwist
import Langlands.Endoscopy.TwistedGL.OrderedBlocks

/-! # Standard GL subgroups and signed representatives under the pinned twist -/

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear NormalizedIntertwining

universe u v

/-- Pinned twist on matrix subgroups and Tits lifts, and the comparisons of
standard Levi factors and radicals in AGIKMS Lemma 3.4.1. -/
def TwistedSubgroupsStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type v} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1) {n : ℕ},
    let θ := glTwist c n hc
    (∀ u : Equiv.Perm (Fin n), θ (titsLift F u) = titsLift F (thetaWeyl u)) ∧
    (∀ C : BlockShape n,
      (C.parabolic F.Carrier).map θ.toMonoidHom = C.reverse.parabolic F.Carrier ∧
      (C.unipotentSubgroup F.Carrier).map θ.toMonoidHom = C.reverse.unipotentSubgroup F.Carrier ∧
      (C.leviSubgroup F.Carrier).map θ.toMonoidHom = C.reverse.leviSubgroup F.Carrier ∧
      (∀ m : C.Levi F.Carrier, θ (C.leviEmbedding F.Carrier m) =
        C.reverse.leviEmbedding F.Carrier (fun i => glTwist c (C.size i.rev) hc (m i.rev)))) ∧
    (∀ (B : BlockShape n) (A : Strings B) (σ : Equiv.Perm (Fin B.length)),
      A.Matches σ →
      let w := titsLift F (Strings.outer B σ)
      let w' := titsLift F (A.wPrime σ)
      let M := B.leviSubgroup F.Carrier
      let M₁ := A.first.leviSubgroup F.Carrier
      let M₂ := A.second.leviSubgroup F.Carrier
      let N₁ := A.first.unipotentSubgroup F.Carrier
      let wθ := (MulAut.conj w).toMonoidHom.comp θ.toMonoidHom
      let w'θ := (MulAut.conj w').toMonoidHom.comp θ.toMonoidHom
      A.first.parabolic F.Carrier ≤ B.parabolic F.Carrier ∧ M₁ ≤ M ∧
      titsLift F A.w₁ ∈ M ∧ M₁.map (MulAut.conj (titsLift F A.w₁)).toMonoidHom = M₁ ∧
      M₂.map (MulAut.conj (titsLift F A.w₂)).toMonoidHom = M₁ ∧
      M.map wθ = M ∧ M₁.map wθ = M₁ ∧ N₁.map wθ ⊓ M = N₁ ⊓ M ∧ M₂.map w'θ = M₂)

end Langlands.Endoscopy.TwistedGL
