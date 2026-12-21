import Langlands.Endoscopy.Classical.TitsApplication
import Langlands.Endoscopy.Classical.TitsCompatibilityProof
import Langlands.Endoscopy.Classical.TitsPinningProof
import Langlands.Endoscopy.Classical.TitsProductProof

/-! # Based representatives and the product law in a faithful frame -/

namespace Langlands.Endoscopy.ClassicalTits.Frame

open GenericIntertwining

universe u v w

variable {k : Kind} {n : ℕ} {K : Type v} [Field K] [CharZero K]
  {G : Type w} [Group G] [TopologicalSpace G] {A : Frame k n K G}
  {L M N : Levi k n} {D E H : Parabolic G}

/-- Faithfulness identifies the transporting representative with the one
preserving the Borel pair. Its matrix determines all the pinned products. -/
theorem exists_pinned (h : A.Faithful) (t : A.Transport L M D E) (r : A.WeylRange L M D E)
    {a : Signed n} (ha : A.Allows a) (ra : L.Relative M a) :
    ∃ g : G, A.Pinned L M D E a g := by
  obtain ⟨g, hg, -, hc, hf⟩ := t a ha ra
  obtain ⟨j, hj, hb⟩ := r.2.1 a ha ra
  have eq : j = g := h.1 (hj.trans hg.symm)
  subst j
  obtain ⟨hw, hp⟩ := pinnedMatrix.{v} k n a ra.1
  refine ⟨g, hg, hb, hc, hf, hw, fun W hW => hg.trans (hp K W hW), ?_⟩
  intro y t
  rw [hg, matrix_mul_torus ra.1]

/-- Apply the product law to a triple of standard Levis. Transport of the
full Levis is needed only for the final assertion about lifts. -/
theorem path {F : Type u} [Field F] [Algebra F K]
    (h : A.Realizes L D F) (hm : M.Standard) (hn : N.Standard)
    (t₁ : A.Transport L M D E) (t₂ : A.Transport M N E H) (t₃ : A.Transport L N D H)
    (r₁ : A.WeylRange L M D E) (r₂ : A.WeylRange M N E H) (r₃ : A.WeylRange L N D H) :
    A.Path L M N D E H F := by
  intro a b ha hb ra rb
  obtain ⟨g, hg⟩ := exists_pinned h.1 t₁ r₁ ha ra
  obtain ⟨f, hf⟩ := exists_pinned h.1 t₂ r₂ hb rb
  obtain ⟨j, hj⟩ := exists_pinned h.1 t₃ r₃ (ha.comp hb) (ra.comp rb)
  have law := productLaw k n F K G A L M N D h hm hn a b ra rb
  obtain ⟨x, hx, hmul, hc, hs⟩ := law.2.1 g f j hg.1 hf.1 hj.1
  refine ⟨g, f, j, x, eval h x, hg, hf, hj, hx,
    hx.trans (Coroot.defect_eq_sum_counterpart k a b), represents_eval h x, hc, hs, hmul, ?_⟩
  intro fa fb
  let s : Lift D E := ⟨g, hg.2.2.2.1.mpr fa⟩
  let t : Lift E H := ⟨f, hf.2.2.2.1.mpr fb⟩
  let q : Lift D H := ⟨j, hj.2.2.2.1.mpr (fa.comp fb)⟩
  have he : j = f * g * ((eval h x (-1))⁻¹ : D.M) := by
    rw [hmul, Subgroup.coe_inv, mul_inv_cancel_right]
  refine ⟨s, t, q, ⟨(eval h x (-1))⁻¹, Subgroup.inv_mem _ hc, he⟩,
    rfl, rfl, rfl, inv_inv _, ?_⟩
  change (eval h x (-1))⁻¹ ^ 2 = 1
  rw [inv_pow, hs, inv_one]

end Langlands.Endoscopy.ClassicalTits.Frame
