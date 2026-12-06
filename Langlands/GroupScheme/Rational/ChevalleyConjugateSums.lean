import Langlands.GroupScheme.Rational.ChevalleyOrbitDescent

/-! # Conjugate-sum decompositions at the endpoints of height descent -/

noncomputable section

open CategoryTheory AlgebraicGeometry RootPairing
open scoped BigOperators CategoryTheory.MonObj

universe u

namespace Langlands.GroupScheme

open LinearAlgebra.RootDatumPairedPaths SplitExistence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem mem_support_of_height_eq_one {J X Y : Type*} [Finite J]
    [AddCommGroup X] [AddCommGroup Y] {D : RootDatum J X Y} {b : D.Base}
    {α : J} (h : b.height α = 1) : α ∈ b.support := by
  have hp : b.IsPos α := by rw [b.isPos_iff, h]; exact Int.one_pos
  apply (hp.induction_on_add (p := fun i => b.IsPos i ∧ (b.height i = 1 → i ∈ b.support))
    (fun _ hi => ⟨b.isPos_of_mem_support hi, fun _ => hi⟩) ?_).2 h
  intro i j k hk hi hj
  refine ⟨hi.1.add (b.isPos_of_mem_support hj) hk, fun h₁ => ?_⟩
  rw [b.height_add hk, b.height_one_of_mem_support hj] at h₁
  have hpos : 0 < b.height i := hi.1
  omega

private theorem eq_or_swap_of_simple_sum {J X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {D : RootDatum J X Y} {b : D.Base} (a c d e : b.support)
    (h : D.root a + D.root c = D.root d + D.root e) :
    (a = d ∧ c = e) ∨ (a = e ∧ c = d) := by
  classical
  let f (z i : b.support) : ℤ := if i = z then 1 else 0
  have hs (z : b.support) : ∑ i, f z i • D.root i = D.root z := by
    simp [f, ite_smul]
  have he : (fun i => f a i + f c i) = (fun i => f d i + f e i) := by
    apply coeff_eq_of_sum_eq (b := b)
    simp only [add_smul, Finset.sum_add_distrib, hs, h]
  have ha : a = d ∨ a = e := by
    by_contra! hne
    have hh := congrFun he a
    simp only [f, ite_eq_left rfl, ite_eq_right hne.1, ite_eq_right hne.2, add_zero] at hh
    split at hh <;> omega
  rcases ha with rfl | rfl
  · exact Or.inl ⟨rfl, Subtype.ext (D.root.injective (add_left_cancel h))⟩
  · rw [add_comm (D.root d)] at h
    exact Or.inr ⟨rfl, Subtype.ext (D.root.injective (add_left_cancel h))⟩

namespace GaloisCompatiblePinningData

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (P : GaloisCompatiblePinningData k K G)

local notation "D" => P.pinning.rootDatum
local notation "b" => P.pinning.base
local notation "J" => P.pinning.rootIndex
local notation "Γ" => (K ≃ₐ[k] K)
local notation "partnerOf" => partner P.action

private local instance : Mono P.pinning.inclusion.hom.hom.left := P.pinning.isMaximalTorus.2.1.mono
private local instance : InvolutiveNeg J := (D).indexNeg

theorem root_neg (α : J) : (D).root (-α) = -(D).root α :=
  (D).root_eq_neg_iff.mpr rfl

theorem IsConjugateSum.neg {P : GaloisCompatiblePinningData k K G}
    {α δ δ' : P.pinning.rootIndex} (h : P.IsConjugateSum α δ δ') :
    P.IsConjugateSum (-α) (-δ) (-δ') := by
  obtain ⟨hne, ⟨σ, hσ⟩, hsum⟩ := h
  refine ⟨fun he => hne (neg_injective he), ⟨σ, (P.isGaloisImage_iff σ _ _).mpr ?_⟩, ?_⟩
  · rw [P.rootIndexAction_neg, (P.isGaloisImage_iff σ _ _).mp hσ]
  · simp only [P.root_neg, hsum, neg_add]

theorem isConjugateSum_galois (σ : Γ) {α δ δ' : J}
    (h : P.IsConjugateSum α δ δ') :
    P.IsConjugateSum (P.rootIndexAction σ α) (P.rootIndexAction σ δ)
      (P.rootIndexAction σ δ') := by
  obtain ⟨hne, ⟨τ, hτ⟩, hsum⟩ := h
  refine ⟨fun he => hne ((P.rootIndexAction σ).injective he),
    ⟨σ * τ * σ⁻¹, (P.isGaloisImage_iff _ _ _).mpr ?_⟩, P.root_rootIndexAction_add σ hsum⟩
  rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, Equiv.Perm.mul_apply,
    (P.isGaloisImage_iff τ _ _).mp hτ]

theorem rootIndexAction_normalizerRootPerm (n : normalizerPoints P.pinning.inclusion)
    (hn : ∀ σ : Γ, P.pinningNormalizerGaloisAut σ n = n) (σ : Γ) (α : J) :
    P.rootIndexAction σ (P.pinning.normalizerRootPerm n α) =
      P.pinning.normalizerRootPerm n (P.rootIndexAction σ α) := by
  simpa only [hn σ] using (P.normalizerRootPerm_galois σ n α).symm

theorem isConjugateSum_normalizerRootPerm_iff (n : normalizerPoints P.pinning.inclusion)
    (hn : ∀ σ : Γ, P.pinningNormalizerGaloisAut σ n = n) (α δ δ' : J) :
    P.IsConjugateSum (P.pinning.normalizerRootPerm n α) (P.pinning.normalizerRootPerm n δ)
      (P.pinning.normalizerRootPerm n δ') ↔ P.IsConjugateSum α δ δ' := by
  let f := P.pinning.normalizerRootPerm n
  let w := weylAction P.pinning.inclusion n
  have he : (∃ τ : Γ, P.IsGaloisImage τ (f δ) (f δ')) ↔ ∃ τ : Γ, P.IsGaloisImage τ δ δ' := by
    simp only [P.isGaloisImage_iff, f, P.rootIndexAction_normalizerRootPerm n hn,
      (P.pinning.normalizerRootPerm n).injective.eq_iff]
  have hw : w ((D).root α) = w ((D).root δ) + w ((D).root δ') ↔
      (D).root α = (D).root δ + (D).root δ' := by
    rw [← w.map_add, w.injective.eq_iff]
  change (f δ ≠ f δ' ∧ (∃ τ, P.IsGaloisImage τ (f δ) (f δ')) ∧
    (D).root (f α) = (D).root (f δ) + (D).root (f δ')) ↔ _
  rw [he, f.injective.ne_iff]
  simp only [f, P.pinning.root_normalizerRootPerm, hw, w, IsConjugateSum]

private theorem height_of_isConjugateSum {α δ δ' : J} (h : P.IsConjugateSum α δ δ') :
    (b).height α = 2 * (b).height δ ∧ (b).height δ = (b).height δ' := by
  obtain ⟨-, ⟨σ, hσ⟩, hsum⟩ := h
  have he := P.height_rootIndexAction σ δ
  rw [(P.isGaloisImage_iff σ _ _).mp hσ] at he
  exact ⟨by rw [(b).height_add hsum, he, two_mul], he.symm⟩

theorem not_isConjugateSum_simple (a : (b).support) (δ δ' : J) :
    ¬ P.IsConjugateSum a δ δ' := by
  intro h
  have he := (P.height_of_isConjugateSum h).1
  rw [(b).height_one_of_mem_support a.property] at he
  omega

theorem isConjugateSum_simpleBlockRoot {a : (b).support} (ha : partnerOf a ≠ a) :
    P.IsConjugateSum (P.simpleBlockRoot a) a (partnerOf a) := by
  refine ⟨fun h => ha (Subtype.ext h.symm), ?_, P.root_simpleBlockRoot_of_ne ha⟩
  obtain ⟨σ, hσ⟩ := P.exists_action_eq_partnerOf a
  exact ⟨σ, (P.isGaloisImage_iff σ _ _).mpr (by rw [P.rootIndexAction_simple, hσ])⟩

theorem eq_or_swap_of_isConjugateSum_simpleBlockRoot {a : (b).support} (ha : partnerOf a ≠ a)
    {δ δ' : J} (h : P.IsConjugateSum (P.simpleBlockRoot a) δ δ') :
    (δ = a ∧ δ' = partnerOf a) ∨ (δ = partnerOf a ∧ δ' = a) := by
  have hr := P.root_simpleBlockRoot_of_ne ha
  have hh := P.height_of_isConjugateSum h
  rw [(b).height_add hr, (b).height_one_of_mem_support a.property,
    (b).height_one_of_mem_support (partnerOf a).property] at hh
  have hd : (b).height δ = 1 := by omega
  have hd' : (b).height δ' = 1 := by omega
  let d : (b).support := ⟨δ, mem_support_of_height_eq_one hd⟩
  let e : (b).support := ⟨δ', mem_support_of_height_eq_one hd'⟩
  rcases eq_or_swap_of_simple_sum d e a (partnerOf a) (h.2.2.symm.trans hr) with h' | h'
  · exact Or.inl ⟨congrArg Subtype.val h'.1, congrArg Subtype.val h'.2⟩
  · exact Or.inr ⟨congrArg Subtype.val h'.1, congrArg Subtype.val h'.2⟩

theorem action_eq_or_swap_of_fixing_simpleBlockRoot {a : (b).support} (ha : partnerOf a ≠ a)
    (σ : Γ) (hσ : P.rootIndexAction σ (P.simpleBlockRoot a) = P.simpleBlockRoot a) :
    (P.action σ a = a ∧ P.action σ (partnerOf a) = partnerOf a) ∨
      (P.action σ a = partnerOf a ∧ P.action σ (partnerOf a) = a) := by
  have hs := P.root_rootIndexAction_add σ (P.root_simpleBlockRoot_of_ne ha)
  rw [hσ, P.rootIndexAction_simple, P.rootIndexAction_simple,
    P.root_simpleBlockRoot_of_ne ha] at hs
  exact eq_or_swap_of_simple_sum (P.action σ a) (P.action σ (partnerOf a)) a (partnerOf a) hs.symm

end GaloisCompatiblePinningData
end Langlands.GroupScheme
