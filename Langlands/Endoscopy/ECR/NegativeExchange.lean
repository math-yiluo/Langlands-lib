import Langlands.Endoscopy.ECR.NegativePacking
import Langlands.Endoscopy.ECR.MVWQuotient

/-! # Induced transpositions and the maximal negative string -/

noncomputable section
namespace Langlands.Endoscopy.ECR.NegativePacking
open Langlands.Endoscopy.Classification Multiset
universe g r s

variable {G : LocalGroup.{g}} (π : G.Irr.{g,r})

/-- Nonvanishing of the Hom space from the specified irreducible. -/
def Occurs (N : SmoothRep.{0,g,s} ℂ G.X) : Prop :=
  ∃ f : (G.model π).representation.IntertwiningMap N.representation, f ≠ 0

variable {π} {N M P : SmoothRep.{0,g,s} ℂ G.X}

theorem Occurs.transport (h : Occurs π N) (e : N.representation.Equiv M.representation) :
    Occurs π M := by
  obtain ⟨f,hf⟩ := h
  refine ⟨e.toIntertwiningMap.comp f, fun he => hf ?_⟩
  ext x
  apply e.injective
  change e.toLinearEquiv (f x) = e.toLinearEquiv 0
  rw [_root_.map_zero]
  exact DFunLike.congr_fun he x

/-- An equivariant map either detects the irreducible or kills it. In the
second case lift into the actual kernel and use its given identification. -/
theorem Occurs.kernel_or_image (h : Occurs π N)
    (u : N.representation.IntertwiningMap M.representation)
    (e : u.ker.toRepresentation.Equiv P.representation) : Occurs π P ∨ Occurs π M := by
  obtain ⟨f,hf⟩ := h
  by_cases he : u.comp f = 0
  · have hk (x) : f x ∈ u.ker.toSubmodule := DFunLike.congr_fun he x
    let l : (G.model π).representation.IntertwiningMap u.ker.toRepresentation :=
      { toLinearMap := f.toLinearMap.codRestrict _ hk
        isIntertwining' := fun g => by
          apply LinearMap.ext
          intro x
          apply Subtype.ext
          exact f.isIntertwining _ _ g x }
    left
    refine ⟨e.toIntertwiningMap.comp l, fun hz => hf ?_⟩
    ext x
    have hl : l x = 0 := e.injective (by rw [_root_.map_zero]; exact DFunLike.congr_fun hz x)
    exact congrArg Subtype.val hl
  · exact .inr ⟨u.comp f, he⟩

/-- An induction with the indicated multiset of nested segments and ordered
remaining factors. Only indices at the rank of `G` are relevant. -/
abbrev Family (G : LocalGroup.{g}) := Multiset ℕ → List (ℕ × ℕ) → SmoothRep.{0,g,s} ℂ G.X

variable (D : Family.{g,s} G)

/-- The maps after inducing with all the other factors. For adjacent linked
segments it suffices to identify the kernel, without describing the cokernel. -/
structure Transpositions : Prop where
  nested : ∀ A z t, Nonempty ((D A ((0,z) :: t)).representation.Equiv
    (D (z ::ₘ A) t).representation)
  unlinked : ∀ A z i t, z ≠ i → Nonempty
    ((D (z ::ₘ A) ((i+1,i+1) :: t)).representation.Equiv
      (D A ((i+1,i+1) :: (0,z) :: t)).representation)
  linked : ∀ A i t, ∃ u : (D (i ::ₘ A) ((i+1,i+1) :: t)).representation.IntertwiningMap
      (D A ((i+1,i+1) :: (0,i) :: t)).representation,
    Nonempty (u.ker.toRepresentation.Equiv (D ((i+1) ::ₘ A) t).representation)

variable {D} (H : Transpositions D)
include H

/-- Maximality is used only to exclude a leading higher singleton. -/
theorem Transpositions.rules (hx : ∀ i t, ¬ Occurs π (D 0 ((i+1,i+1) :: t))) :
    Rules (fun A t => Occurs π (D A t)) where
  absorb := by
    intro z A t h
    obtain ⟨e⟩ := H.nested A z t
    exact h.transport e
  exchange := by
    intro z i A t h
    by_cases hz : z = i
    · subst z
      obtain ⟨u,⟨e⟩⟩ := H.linked A i t
      exact (h.kernel_or_image u e).elim (fun hk => .inr ⟨rfl, hk⟩) Or.inl
    · obtain ⟨e⟩ := H.unlinked A z i t hz
      exact .inl (h.transport e)
  maximal := hx _ _

/-- The embedding (♮) on smooth models, with the actual injection as output. -/
theorem Transpositions.embedding {k : ℕ → ℕ} {n : ℕ} (hs : k (n+1) = 0)
    (hx : ∀ i t, ¬ Occurs π (D 0 ((i+1,i+1) :: t)))
    (h : Occurs π (D 0 (word k (n+1)))) :
    (∀ j, j < n → k (j+1) ≤ k j) ∧
    ∃ f : (G.model π).representation.IntertwiningMap (D (negativeSegments id n k) []).representation,
      Function.Injective f := by
  obtain ⟨hle,f,hf⟩ := pack (H.rules hx) hs h
  let _ : (G.model π).representation.IsIrreducible := π.val.exists_eq.choose_spec.choose
  exact ⟨hle, f, (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf⟩

end Langlands.Endoscopy.ECR.NegativePacking
