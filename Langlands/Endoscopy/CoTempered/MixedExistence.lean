import Langlands.Endoscopy.CoTempered.MixedTerminal
import Langlands.Representation.Smooth.Schur.Proof

/-! # Finding a terminal scalar from the untwisted GL Aubert image -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open Aubert Aubert.Twisted SmoothRep
universe u v w
set_option maxHeartbeats 1400000

namespace TraceDiagram
variable {G : Type u} [Group G] [TopologicalSpace G] {C : TraceDiagram.{u,v} G}
  {W : Type w} [AddCommGroup W] [Module ℂ W] {π : Representation ℂ G W}
  {m : ℕ} {q : (C.ρ m).IntertwiningMap π}

theorem Resolves.signedOp_eq_of_detects (h : C.Resolves m q) (hi : π.IsIrreducible)
    (θ : G → G) (ht : ∀ g v, C.op m (C.ρ m g v) = C.ρ m (θ g) (C.op m v))
    (A : W ≃ₗ[ℂ] W) (hA : ∀ g y, A (π g y) = π (θ g) (A y)) (β : ℂ)
    (he : C.Detects m q A.toLinearMap β) : h.signedOp = β • A.toLinearMap := by
  ext y
  obtain ⟨v,rfl⟩ := h.2.2 y
  rw [h.signedOp_apply, C.op_signed m hi q h θ A.toLinearMap ht hA β he, smul_smul,
    ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, LinearMap.smul_apply]

/-- A surjective action at the last degree gives a nonzero comparison
scalar with any invertible twist on the irreducible admissible quotient. -/
theorem Resolves.exists_detects (h : C.Resolves m q) (hi : π.IsIrreducible) (ha : IsAdmissible π)
    (θ : G → G) (ht : ∀ g v, C.op m (C.ρ m g v) = C.ρ m (θ g) (C.op m v))
    (ho : Function.Surjective (C.op m)) (A : W ≃ₗ[ℂ] W)
    (hA : ∀ g y, A (π g y) = π (θ g) (A y)) :
    ∃ β : ℂ, β ≠ 0 ∧ C.Detects m q A.toLinearMap β := by
  let F : π.IntertwiningMap π := ⟨A.symm.toLinearMap.comp h.signedOp, fun g => by
    apply LinearMap.ext
    intro y
    change A.symm (h.signedOp (π g y)) = π g (A.symm (h.signedOp y))
    apply A.injective
    rw [A.apply_symm_apply, h.twists θ ht, hA, A.apply_symm_apply]⟩
  obtain ⟨β,hβ,_⟩ := admissibleSchur_scalarEndomorphism π ha hi F
  have eq (v : C.V m) : q (C.op m v) = ((-1 : ℂ)^m * β) • A.toLinearMap (q v) := by
    have hv := congrArg (fun f : π.IntertwiningMap π => f (q v)) hβ
    change A.symm (h.signedOp (q v)) = β • q v at hv
    have hq := congrArg A hv
    rw [A.apply_symm_apply, h.signedOp_apply, map_smul] at hq
    rw [mul_smul]
    change _ = (-1 : ℂ)^m • β • A (q v)
    rw [← hq, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  let := hi
  let : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) π.asModule
  obtain ⟨w,hw⟩ := exists_ne (0 : W)
  obtain ⟨v,rfl⟩ := h.2.2 w
  refine ⟨β, ?_, v, hw, eq v⟩
  obtain ⟨x,rfl⟩ := ho v
  intro h0
  exact hw ((eq x).trans (by rw [h0,mul_zero,zero_smul]))
end TraceDiagram

private theorem signedDegree_surjective {n : ℕ}
    (B : CutComplex.Diagram.{0,v} (Fin (n - 1)))
    (f : ∀ s : Cuts n, B.Obj (reflect s) ≃ₗ[ℂ] B.Obj s) (k : ℕ) :
    Function.Surjective (signedDegree B f k) := by
  let R := {s : Cuts n // s.card = k}
  let r : R → R := fun s => ⟨reflect s.1, (Finset.card_map _).trans s.2⟩
  have hr : Function.Involutive r := by
    intro s
    apply Subtype.ext
    have h : (roots n).toEmbedding.trans (roots n).toEmbedding = Function.Embedding.refl _ := by
      ext i : 1
      exact Fin.rev_rev i
    change reflect (reflect s.1) = s.1
    rw [reflect, reflect, Finset.map_map, h, Finset.map_refl]
  let e : R ≃ R := ⟨r,r,hr,hr⟩
  intro y
  let z : ∀ s : R, B.Obj (r s).1 := fun s =>
    (f s.1).symm ((orientationSign (roots n) (r s).1)⁻¹ • y s)
  obtain ⟨x,hx⟩ := (Equiv.piCongrLeft' (fun s : R => B.Obj s.1) e).surjective z
  refine ⟨x, ?_⟩
  funext s
  have hxs : x (r s) = z s := congrFun hx s
  have hne : orientationSign (roots n) (r s).1 ≠ 0 := by
    unfold orientationSign
    exact pow_ne_zero _ (by simp)
  change orientationSign (roots n) (r s).1 • f s.1 (x (r s)) = y s
  rw [hxs]
  exact (congrArg (fun t => orientationSign (roots n) (r s).1 • t)
    ((f s.1).apply_symm_apply _)).trans (smul_inv_smul₀ hne _)

namespace GLComplex
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData} {n : ℕ}
    (X : GLComplex.{u,v} D n)

theorem op_surjective (k : ℕ) : letI := D.topology
    Function.Surjective (X.traceDiagram.op k) :=
  signedDegree_surjective.{max u v} (n := n) (ActualCutComplex.diagram D (action D X.A))
    (unsigned D X.θ X.A X.T X.ht X.m X.c) k

/-- Identification up to sign in the ordinary finite-length Grothendieck group. -/
def OrdinaryImage (W : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear n E.Carrier))
    (hW : letI := D.topology; W.representation.IsIrreducible) : Prop :=
  letI := D.topology
  let x := GeneralLinear.finiteLengthClass n E.Carrier X.A X.finite
  let y := GeneralLinear.finiteLengthClass n E.Carrier W (hasFiniteLength_of_isIrreducible hW)
  alternatingOperator.{u,v} E D n x = y ∨ alternatingOperator.{u,v} E D n x = -y

theorem last_equiv (B : GeneralLinear.BlockShape n) (hs : X.Supported B) :
    letI := D.topology
    ∀ (W : SmoothRep.{0,u,max u v} ℂ (GeneralLinear n E.Carrier))
      (hW : W.representation.IsIrreducible), X.OrdinaryImage W hW →
      Nonempty ((X.last (B.length - 1)).val.representation.Equiv W.representation) := by
  let := D.topology
  intro W hW he
  have hc := (X.signed_class B hs).symm
  let Z := X.last (B.length - 1)
  have ht := hasFiniteLength_of_isIrreducible hW
  have hne := ofRepresentation_ne_neg_irreducible Z.val W Z.property hW ht
  apply (ofRepresentation_eq_irreducible_iff Z.val W Z.property hW ht).mp
  unfold OrdinaryImage at he
  dsimp only at he
  rcases he with he | he <;> rw [he] at hc <;>
    rcases neg_one_pow_eq_or ℤ (n - B.length) with h | h <;>
    simp only [h, one_smul, neg_smul, neg_neg] at hc
  · exact hc
  · exact (hne hc).elim
  · exact (hne hc).elim
  · exact hc

/-- The identification of an ordinary irreducible Aubert image supplies a
nonzero scalar on the actual twisted terminal object. -/
theorem exists_terminalComparison (hn : 0 < n) :
    letI := D.topology
    X.A.representation.IsIrreducible →
    ∀ (W : SmoothRep.{0,u,max u v} ℂ (GeneralLinear n E.Carrier))
      (hW : W.representation.IsIrreducible), X.OrdinaryImage W hW →
    ∀ A : W ≃ₗ[ℂ] W, (∀ g y, A (W.representation g y) = W.representation (X.θ g) (A y)) →
      ∃ β : ℂ, β ≠ 0 ∧ X.TerminalComparison W.representation A β := by
  let := D.topology
  intro hX W hW he A hA
  obtain ⟨B,hs⟩ := X.exists_support hn hX
  obtain ⟨e⟩ := X.last_equiv B hs W hW he
  let t := e.toIntertwiningMap
  have ht : t ≠ 0 := by
    let := hW
    let : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear n E.Carrier))
      W.representation.asModule
    obtain ⟨w,hw⟩ := exists_ne (0 : W)
    obtain ⟨x,rfl⟩ := e.surjective w
    intro h
    exact hw (congrArg (fun f => (f : (X.last (B.length - 1)).val.representation.IntertwiningMap
      W.representation) x) h)
  have h := X.resolves_comp B hs hX hW t ht
  have ha := glFiniteLengthAdmissibility E D n W (hasFiniteLength_of_isIrreducible hW)
  obtain ⟨β,hβ,hd⟩ := h.exists_detects hW ha X.θ (X.equivariant _) (X.op_surjective _) A hA
  exact ⟨β,hβ,B,t,hs,hd⟩

end GLComplex
end Langlands.Endoscopy.TwistedAubert
