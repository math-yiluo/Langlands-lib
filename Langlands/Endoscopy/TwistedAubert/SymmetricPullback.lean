import Langlands.Endoscopy.TwistedAubert.GLChainProof
import Langlands.Endoscopy.TwistedAubert.CutRows
import Langlands.Endoscopy.TwistedGL.TwistedSubgroupsProof
import Langlands.Representation.Tensor.FiniteRegrouping

/-! # Pinned pullback of induction at a symmetric parabolic -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear InductionTransport Aubert.General.GroupTransport
universe u v w
set_option maxHeartbeats 900000

variable {n : ℕ} {K : Type w} [Field K]

private theorem embedding_iff {L : Type u} [Field L] {B C : BlockShape n}
    (h : B = C) (x : B.Levi L) (y : C.Levi L) :
    B.leviEmbedding L x = C.leviEmbedding L y ↔
      ∀ (i : Fin B.length) (j : Fin C.length), i.val = j.val → HEq (x i) (y j) := by
  subst C
  rw [(B.leviEmbedding_injective L).eq_iff]
  constructor
  · rintro rfl i j he
    rw [Fin.ext he]
  · exact fun e => funext fun i => eq_of_heq (e i i rfl)

/-- On a symmetric list of blocks, reversing just the order of the blocks
commutes with the automorphism of the Levi induced by the pinning. -/
theorem twist_reverse_levi {L : Type u} [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (hσ : σ * σ = 1) {B : BlockShape n} (hB : B.reverse = B)
    (x y : B.Levi L)
    (h : glTwist σ n hσ (B.reverse.leviEmbedding L (fun i => x i.rev)) =
      B.reverse.leviEmbedding L (fun i => y i.rev)) :
    glTwist σ n hσ (B.leviEmbedding L x) = B.leviEmbedding L y := by
  erw [TwistedGL.glTwist_leviEmbedding_field σ hσ B.reverse,
    embedding_iff (congrArg BlockShape.reverse hB)] at h
  erw [TwistedGL.glTwist_leviEmbedding_field, embedding_iff hB]
  change ∀ i j : Fin B.length, i.val = j.val →
    HEq (glTwist σ (B.size i.rev) hσ (x i.rev)) (y j)
  intro i j he
  have hh := h i.rev j.rev (congrArg Fin.val (congrArg Fin.rev (Fin.ext he)))
  let P (i j : Fin B.length) := HEq (glTwist σ (B.size i) hσ (x i)) (y j)
  change P i.rev.rev.rev j.rev.rev at hh
  rw [Fin.rev_rev, Fin.rev_rev] at hh
  exact hh

/-- Transport an operator on the inducing tensor by reversing the factors. -/
def reverseAction {k : ℕ} {V : Fin k → Type v}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (A : PiTensorProduct ℂ V ≃ₗ[ℂ] PiTensorProduct ℂ V) :
    PiTensorProduct ℂ (fun i : Fin k => V i.rev) ≃ₗ[ℂ]
      PiTensorProduct ℂ (fun i : Fin k => V i.rev) :=
  let R := PiTensorProduct.reindex ℂ V Fin.revPerm.symm
  R.symm.trans (A.trans R)

/-- Reindexing the external tensor carries the same pinned action to the
inducing representation for the reversed order. -/
theorem twist_reverse_tensor {L : Type u} [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (hσ : σ * σ = 1) {B : BlockShape n} (hB : B.reverse = B)
    {V : Fin B.length → Type v} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ (GeneralLinear (B.size i) L) (V i))
    (A : PiTensorProduct ℂ V ≃ₗ[ℂ] PiTensorProduct ℂ V)
    (ha : ∀ x y : B.Levi L, glTwist σ n hσ (B.leviEmbedding L x) = B.leviEmbedding L y →
      ∀ v, A (FiniteTensor.external ρ x v) = FiniteTensor.external ρ y (A v)) :
    let τ := FiniteTensor.external (fun i : Fin B.length => ρ i.rev)
    ∀ x y : B.reverse.Levi L,
      glTwist σ n hσ (B.reverse.leviEmbedding L x) = B.reverse.leviEmbedding L y →
      ∀ v, reverseAction A (τ x v) = τ y (reverseAction A v) := by
  intro τ x y h v
  let R := (FiniteTensor.reindexEquiv Fin.revPerm ρ).toLinearEquiv
  change R (A (R.symm (τ x v))) = τ y (R (A (R.symm v)))
  let r := FiniteTensor.reindexGroup (fun i => GeneralLinear (B.size i) L) Fin.revPerm
  have hh := twist_reverse_levi σ hσ hB (r.symm x) (r.symm y) (by
    change glTwist σ n hσ (B.reverse.leviEmbedding L (r (r.symm x))) =
      B.reverse.leviEmbedding L (r (r.symm y))
    erw [r.apply_symm_apply,r.apply_symm_apply]
    exact h)
  have hr (g : B.reverse.Levi L) (z) :
      R (FiniteTensor.external ρ (r.symm g) z) = τ g (R z) :=
    FiniteTensor.reindexEquiv_apply_action Fin.revPerm ρ g z
  have hv : R.symm (τ x v) = FiniteTensor.external ρ (r.symm x) (R.symm v) := by
    apply R.injective
    erw [hr,R.apply_symm_apply,R.apply_symm_apply]
  rw [hv,ha _ _ hh,hr]

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData}
    {θ : letI := D.topology; GeneralLinear n E.Carrier ≃ₜ* GeneralLinear n E.Carrier}

/-- On a symmetric shape the half modulus, parabolic and Levi projection
are all compatible with the automorphism acting on the cut diagram. -/
theorem Matches.at_shape (m : Matches D θ) (B : BlockShape n) (hB : B.reverse = B) :
    letI := D.topology
    ∃ hp : ∀ g, g ∈ B.parabolic E.Carrier ↔ θ g ∈ B.parabolic E.Carrier,
      (∀ b, D.parabolicHalfModulus B (subgroupEquiv θ hp b) = D.parabolicHalfModulus B b) ∧
      ∀ b, θ (B.leviEmbedding E.Carrier (B.leviProjection E.Carrier b)) =
        B.leviEmbedding E.Carrier (B.leviProjection E.Carrier (subgroupEquiv θ hp b)) := by
  let := D.topology
  have hs : reflect B.cuts = B.cuts := (RowOrbits.reverse_cuts B).symm.trans (congrArg _ hB)
  have hp := m.parabolic B.cuts
  have hl := m.levi B.cuts
  have hu := m.radical B.cuts
  let H (C B : BlockShape n) : Prop :=
    ∃ h : ∀ g, g ∈ C.parabolic E.Carrier ↔ θ g ∈ B.parabolic E.Carrier,
      ∀ b, D.parabolicHalfModulus B (subgroupEquiv θ h b) = D.parabolicHalfModulus C b
  have hc : H (Aubert.ActualCutComplex.shape (reflect B.cuts)) (Aubert.ActualCutComplex.shape B.cuts) :=
    ⟨hp,m.half B.cuts⟩
  simp only [hs, Aubert.ActualCutComplex.shape, BlockShape.cutEquiv_symm_cuts] at hl hu hc
  obtain ⟨h,hc⟩ := hc
  refine ⟨h,hc,fun b => ?_⟩
  let a := B.leviProjection E.Carrier b
  obtain ⟨y,hy⟩ := (hl _).mp (show B.leviEmbedding E.Carrier a ∈ B.leviSubgroup E.Carrier from
    ⟨a,rfl⟩)
  let b' := subgroupEquiv θ h b
  have hrad : b'.val * (B.leviEmbedding E.Carrier y)⁻¹ ∈ B.unipotentSubgroup E.Carrier := by
    rw [hy, ← map_inv]
    change θ b.val * θ _ ∈ _
    rw [← map_mul]
    exact (hu _).mp ⟨_,(B.unipotentPart E.Carrier b).property,rfl⟩
  obtain ⟨z,hz,hval⟩ := hrad
  have hz' : z = b' * (B.leviInParabolic E.Carrier y)⁻¹ := Subtype.ext hval
  change B.leviProjection E.Carrier z = 1 at hz
  rw [hz',map_mul,map_inv,B.leviProjection_section,mul_inv_eq_one] at hz
  exact hy.symm.trans (congrArg (B.leviEmbedding E.Carrier) hz.symm)

/-- Lift an automorphism of inducing data to the actual normalized induction.
The value of the lift at the identity fixes its normalization. -/
theorem Matches.lift_induced (m : Matches D θ) (B : BlockShape n) (hB : B.reverse = B) :
    letI := D.topology
    letI := D.valuativeRel
    letI := D.localField
    ∀ (V : SmoothRep.{0,u,v} ℂ (B.Levi E.Carrier)) (A : V ≃ₗ[ℂ] V),
      (∀ x y : B.Levi E.Carrier, θ (B.leviEmbedding E.Carrier x) = B.leviEmbedding E.Carrier y →
        ∀ v, A (V.representation x v) = V.representation y (A v)) →
      let I := (D.normalizedParabolicInductionFunctor B).obj V
      ∃ S : I ≃ₗ[ℂ] I,
        (∀ g f, S (I.representation g f) = I.representation (θ g) (S f)) ∧
        (∀ f g, Induction.eval (B.parabolic E.Carrier)
          (B.inducingRepresentation (D.leviHalfCharacter B) V.representation) (S f) (θ g) =
          A (Induction.eval (B.parabolic E.Carrier)
            (B.inducingRepresentation (D.leviHalfCharacter B) V.representation) f g)) := by
  let := D.topology
  let := D.valuativeRel
  let := D.localField
  intro V A ha I
  obtain ⟨hp,hc,hl⟩ := m.at_shape B hB
  let χ := B.inflateCharacter (D.leviHalfCharacter B)
  let ρ := V.representation.comp (B.leviProjection E.Carrier)
  let c : Change θ χ χ ρ ρ := ⟨hp,hc,A,fun b => ha _ _ (hl b)⟩
  refine ⟨c.pullback.toLinearEquiv, fun g f => ?_, fun f g => ?_⟩
  · exact Representation.IntertwiningMap.isIntertwining _ _ c.pullback.toIntertwiningMap g f
  · change A (Induction.eval _ _ f (θ.symm (θ g))) = A (Induction.eval _ _ f g)
    rw [θ.symm_apply_apply]

end Langlands.Endoscopy.TwistedAubert
