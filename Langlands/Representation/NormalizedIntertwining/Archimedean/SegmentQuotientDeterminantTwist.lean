import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockDeterminantTwist
import Langlands.Representation.NormalizedIntertwining.Archimedean.InducedDeterminantTwist
import Langlands.Representation.NormalizedIntertwining.Archimedean.Presentations

/-!
# Shifting segment quotients by a determinant character

Uniform shifts of all the exponents in a segment carry its quotient maps
to quotient maps of the twisted representations.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {n d k : ℕ} {hd : 0 < d} {h : (k + 1) * d = n}
  {J : Block F n} {δ : Block F d} {a : ℝ}

/-- Twisting a segment quotient by `|det|_F^s` shifts its starting exponent by `s`. -/
theorem isSegmentQuotient_determinantTwist (s : ℝ) (hJ : IsSegmentQuotient J δ k hd h a) :
    IsSegmentQuotient (blockDeterminantTwist J s) δ k hd h (a + s) := by
  obtain ⟨hirr, q, hq, hsurj⟩ := hJ
  let B := repeatedShape k d hd h
  let π : Blocks F B := fun _ => δ
  let t : Fin B.length → ℂ := fun c => ((a + k - (c : ℕ) : ℝ) : ℂ)
  let t' := t + fun _ => (s : ℂ)
  have ht : t' = fun c : Fin B.length => ((a + s + k - (c : ℕ) : ℝ) : ℂ) := by
    ext c
    change ((a + k - (c : ℕ) : ℝ) : ℂ) + (s : ℂ) =
      ((a + s + k - (c : ℕ) : ℝ) : ℂ)
    rw [← Complex.ofReal_add]
    congr 1
    ring
  refine ⟨blockDeterminantTwist_irreducibleAdmissible J s hirr, ?_⟩
  rw [← ht]
  let e : inducedKFinite π t ≃ₗ[ℂ] inducedKFinite π t' := inducedDeterminantTwistKFinite π t s
  let eJ := blockDeterminantTwistKFinite J s
  let Q : inducedKFinite π t' →ₗ[ℂ] (blockDeterminantTwist J s).KFinite :=
    eJ.toLinearMap.comp (q.comp e.symm.toLinearMap)
  have hQ (v : inducedKFinite π t) : Q (e v) = eJ (q v) := by
    change eJ (q (e.symm (e v))) = eJ (q v)
    rw [e.symm_apply_apply]
  have hq' := HarishChandraPair.mem_coefficientIntertwiners.mp hq
  refine ⟨Q, HarishChandraPair.mem_coefficientIntertwiners.mpr ⟨?_, ?_⟩,
    eJ.surjective.comp (hsurj.comp e.symm.surjective)⟩
  · intro l v
    obtain ⟨u, rfl⟩ := e.surjective v
    have hK : inducedRep π t' l (e u) = e (inducedRep π t l u) :=
      inducedDeterminantTwistKFinite_rep π t s l u
    rw [hK, hQ, hQ, hq'.1]
    exact (blockDeterminantTwistKFinite_rep J s l (q u)).symm
  · intro X v
    obtain ⟨u, rfl⟩ := e.surjective v
    have hX : inducedLie π t' X (e u) =
        e (inducedLie π t X u) + determinantTwistDifferential F n s X • e u :=
      inducedDeterminantTwistKFinite_lie π t s X u
    rw [hX, map_add, map_smul, hQ, hQ, hq'.2]
    exact (blockDeterminantTwistKFinite_lie J s X (q u)).symm

/-- A quotient of the reflected segment is obtained by shifting each exponent by `-2a-k`. -/
theorem exists_reflectedSegmentQuotient (hJ : IsSegmentQuotient J δ k hd h a) :
    ∃ J' : Block F n, IsSegmentQuotient J' δ k hd h (-a - (k : ℝ)) := by
  let s : ℝ := -2 * a - k
  have hs : a + s = -a - (k : ℝ) := by dsimp [s]; ring
  exact ⟨blockDeterminantTwist J s, hs ▸ isSegmentQuotient_determinantTwist s hJ⟩

end Langlands.NormalizedIntertwining.Archimedean
