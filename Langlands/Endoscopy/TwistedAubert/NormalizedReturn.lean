import Langlands.Endoscopy.TwistedAubert.RationalComparison
import Langlands.Representation.NormalizedIntertwining.AffineRestriction
import Langlands.Representation.NormalizedIntertwining.CocycleProof
import Langlands.Representation.NormalizedIntertwining.SquareIntegrableHolomorphy

/-! # The inverse normalized family on the original parameter space -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.CompactVariation
open GeneralLinear NormalizedIntertwining HarmonicAnalysis Filter _root_.Topology
universe u v
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {T : F.TopologicalData}
    {n : ℕ} {B C : BlockShape n}

section Reindex
variable {π : Blocks.{u,v} T B} {τ : Blocks.{u,v} T C}

/-- Identify a target reindexed by the identity with the original target. -/
def restore {δ : Equiv.Perm (Fin B.length)} (h : δ = 1)
    {η : (Fin B.length → ℂ) → Fin C.length → ℂ}
    (R : RationalFamily τ (permutedBlocks δ π) η (permutedParameter δ)) :
    RationalFamily τ π η id := by
  subst δ
  exact R

theorem restore_denAt {δ : Equiv.Perm (Fin B.length)} (h : δ = 1)
    {η : (Fin B.length → ℂ) → Fin C.length → ℂ}
    (R : RationalFamily τ (permutedBlocks δ π) η (permutedParameter δ)) (s) :
    (restore h R).denAt s = R.denAt s := by
  subst δ
  rfl

theorem restore_value {δ : Equiv.Perm (Fin B.length)} (h : δ = 1)
    {η : (Fin B.length → ℂ) → Fin C.length → ℂ}
    (R : RationalFamily τ (permutedBlocks δ π) η (permutedParameter δ)) (s) (x) (y)
    (he : R.value s x = inducedIdentity π s h y) : (restore h R).value s x = y := by
  subst δ
  exact he

variable {σ : Equiv.Perm (Fin B.length)}
    (Q : RationalFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) σ⁻¹))

private theorem perm_eq (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ) :
    permutedParameter σ s = fun i => (0 : Fin B.length → ℂ) i +
      ∑ k, ((if k = σ⁻¹ i then 1 else 0 : ℤ) : ℂ) * s k := by
  funext i
  simp [permutedParameter]
  rfl

private theorem regular_somewhere : ∃ t, Q.IsRegularAt (permutedParameter σ t) := by
  obtain ⟨s,hs⟩ := Q.den_ne_zero
  refine ⟨fun i => s (σ i),?_⟩
  have e : permutedParameter σ (fun i => s (σ i)) = s := by
    funext i
    exact congrArg s (σ.apply_symm_apply i)
  rw [e]
  exact hs

/-- Pull the opposite presentation back by the forward permutation. -/
def opposite : RationalFamily (permutedBlocks σ π) (permutedBlocks (σ⁻¹ * σ) π)
    (permutedParameter σ) (permutedParameter (σ⁻¹ * σ)) :=
  Q.affineRestrict (permutedParameter σ) 0 (fun i k => if k = σ⁻¹ i then 1 else 0)
    (perm_eq σ) (regular_somewhere Q)

theorem opposite_denAt (s) : (opposite Q).denAt s = Q.denAt (permutedParameter σ s) :=
  RationalFamily.denAt_affineRestrict ..

theorem opposite_value (s) : (opposite Q).value s = Q.value (permutedParameter σ s) := by
  rw [RationalFamily.value,opposite_denAt]
  rfl

/-- The rational map back to the initial model over the initial parameters. -/
def backward : RationalFamily (permutedBlocks σ π) π (permutedParameter σ) id :=
  restore (inv_mul_cancel σ) (opposite Q)

theorem backward_denAt (s) : (backward Q).denAt s = Q.denAt (permutedParameter σ s) :=
  (restore_denAt _ _ s).trans (opposite_denAt Q s)

end Reindex

variable {π : Blocks.{u,max u v} F.canonicalTopologicalData B}
    {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {σ : Equiv.Perm (Fin B.length)}
    {P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    {Q : RationalFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) σ⁻¹)}

private theorem regular_again {s : Fin B.length → ℂ} (δ : Equiv.Perm (Fin B.length)) (h : δ = 1)
    (hP : IsNormalizedPresentation F ψ ν σ π P) (hs : P.IsRegularAt s) :
    IsNormalizedHolomorphicAt F ψ ν (B := permutedShape B δ) σ (permutedBlocks δ π)
      (permutedParameter δ s) := by
  subst δ
  exact ⟨P,hP,hs⟩

set_option maxHeartbeats 1500000 in
theorem backward_inverse
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (hP : IsNormalizedPresentation F ψ ν σ π P)
    (hQ : IsNormalizedPresentation F ψ ν (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π) Q)
    {s : Fin B.length → ℂ} (hs : P.IsRegularAt s) (ht : Q.IsRegularAt (permutedParameter σ s)) :
    (∀ x, (backward Q).value s (P.value s x) = x) ∧
      (∀ y, P.value s ((backward Q).value s y) = y) := by
  obtain ⟨R,hR,hRs⟩ := exists_identity_presentation (ψ := ψ) (ν := ν)
    unnormalizedPresentationExistence_proof.{u,v} hπ _ (inv_mul_cancel σ)
  have he := value_eq_comp_of_normalized normalizedCocycle hπ hP hQ hR hs ht (hRs s).1
  have hid : R.value s = inducedIdentity π s (inv_mul_cancel σ) := by
    rw [RationalFamily.value,normalized_num_of_eq_one ψ ν π (inv_mul_cancel σ) R hR,
      inv_smul_smul₀ (show R.denAt s ≠ 0 from (hRs s).1)]
  have hl : ∀ x, (backward Q).value s (P.value s x) = x := by
    intro x
    apply restore_value (inv_mul_cancel σ) (opposite Q)
    rw [opposite_value]
    exact DFunLike.congr_fun (he.symm.trans hid) x
  refine ⟨hl,fun y => ?_⟩
  have hb := normalizedValue_bijective_of_inverse_holomorphic normalizedCocycle ψ ν π hπ σ s
    ⟨Q,hQ,ht⟩ (regular_again (π := π) (σ⁻¹ * σ) (inv_mul_cancel σ) hP hs)
    (P.value s) ⟨P,hP,hs,rfl⟩
  obtain ⟨x,rfl⟩ := hb.surjective y
  rw [hl]

end Langlands.Endoscopy.TwistedAubert.CompactVariation
