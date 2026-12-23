import Langlands.Endoscopy.Weighted.DiagonalMarkedJets
import Langlands.Endoscopy.Weighted.DiagonalJetDescent

/-! # Residues on free orbits of the diagonal pencil -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} {P : DiagonalPencil k K n} {s : Bool}

/-- Functions on the descended chart invariant under all deck transformations. -/
def deckFixed (P : DiagonalPencil k K n) (s : Bool) : Subalgebra k (P.rationalPatch s) where
  carrier := {a | ∀ ξ, P.rationalDeck s ξ a = a}
  algebraMap_mem' c ξ := (P.rationalDeck s ξ).commutes c
  add_mem' ha hb ξ := by rw [map_add, ha ξ, hb ξ]
  mul_mem' ha hb ξ := by rw [map_mul, ha ξ, hb ξ]

namespace FibrePoint

variable (o : P.FibrePoint s)

/-- Evaluate a descended function at a split point. -/
def residue : P.rationalPatch s →ₐ[k] K :=
  (o.val.restrictScalars k).comp (P.rationalPatch s).val

@[simp] theorem residue_apply (a : P.rationalPatch s) : o.residue a = o.val a.val := rfl

/-- Residue on the quotient by the deck group. -/
def fixedResidue : P.deckFixed s →ₐ[k] K := o.residue.comp (P.deckFixed s).val

@[simp] theorem fixedResidue_apply (a : P.deckFixed s) :
    o.fixedResidue a = o.residue a.val := rfl

variable [NeZero n] {o}

/-- A free orbit permits arbitrary residue, even for invariant functions. -/
theorem Free.fixedResidue_surjective (ho : o.Free) :
    Function.Surjective o.fixedResidue := by
  classical
  intro c
  obtain ⟨a, ha⟩ := interpolate (fun r : P.FibrePoint s => if r = o then c else 0)
  let b := (P.descent s).trace a
  have h (ξ : rootsOfUnity n K) :
      o.residue (P.rationalDeck s ξ b) = if ξ = 1 then c else 0 := by
    change (o.translate ξ).val (∑ σ : Gal(K/k), P.transport s σ a) = _
    rw [map_sum, Finset.sum_eq_single 1]
    · change (o.translate ξ).val ((P.descent s).act 1 a) = _
      rw [(P.descent s).act_one, ha]
      by_cases he : ξ = 1
      · simp [he]
      have hn : o.translate ξ ≠ o := by
        intro ht
        exact he (congrArg Prod.snd (ho (1, ξ) (by simpa [move] using ht)))
      simp [hn, he]
    · intro σ _ hσ
      have hn : (o.translate ξ).conjugate σ⁻¹ ≠ o := by
        intro ht
        have he := ho (σ⁻¹, ξ) (by simpa [move, conjugate_translate] using ht)
        exact hσ (inv_eq_one.mp (congrArg Prod.fst he))
      have ht := ((o.translate ξ).conjugate σ⁻¹).conjugate_transport σ a
      rwa [← conjugate_mul, mul_inv_cancel, conjugate_one, ha, ite_eq_right hn, map_zero] at ht
    · simp
  let := Fintype.ofFinite (rootsOfUnity n K)
  refine ⟨⟨∑ ξ, P.rationalDeck s ξ b, ?_⟩, ?_⟩
  · intro η
    rw [map_sum]
    simp only [← AlgEquiv.mul_apply, ← map_mul]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective η) _ _ fun _ => rfl
  · change o.residue (∑ ξ, P.rationalDeck s ξ b) = c
    simp [map_sum, h, -residue_apply]

theorem Free.residue_surjective (ho : o.Free) : Function.Surjective o.residue := by
  intro c
  obtain ⟨a, ha⟩ := ho.fixedResidue_surjective c
  exact ⟨a.val, ha⟩

end FibrePoint
end Langlands.Endoscopy.Weighted.DiagonalPencil
