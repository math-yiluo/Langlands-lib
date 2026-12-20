import Langlands.Endoscopy.Classical.TitsProduct
import Langlands.Endoscopy.Classical.TitsMatrixProof
import Langlands.Endoscopy.Classical.TitsCentralLatticeProof

/-! # Products of the prescribed representatives in faithful coordinates -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits

open GenericIntertwining

universe u v w

variable {n : ℕ}

/-- Even flip parity is stable under composition, since the flip counts
add modulo two. -/
theorem Signed.even_flips_comp {a b : Signed n} (ha : Even a.flips.card)
    (hb : Even b.flips.card) : Even (b.comp a).flips.card := by
  rw [← ZMod.natCast_eq_zero_iff_even] at ha hb ⊢
  rw [flips_comp_parity, ha, hb, add_zero]

/-- Transport of the full Levis along a composable pair. -/
theorem Levi.FullRelative.comp {k : Kind} {L M N : Levi k n} {a b : Signed n}
    (ha : L.FullRelative M a) (hb : M.FullRelative N b) : L.FullRelative N (b.comp a) := by
  refine ⟨ha.1.comp hb.1, ha.2.1.trans hb.2.1, ?_⟩
  intro he i hi
  change b.perm (a.perm i) = i
  rw [ha.2.2 he i hi, hb.2.2 (ha.2.1 ▸ he) i hi]

namespace Frame

variable {k : Kind} {K : Type v} [Field K] {G : Type w} [Group G] {A : Frame k n K G}

theorem Allows.comp {a b : Signed n} (ha : A.Allows a) (hb : A.Allows b) :
    A.Allows (b.comp a) :=
  fun hk hboth => Signed.even_flips_comp (ha hk hboth) (hb hk hboth)

variable {F : Type u} [Field F] [Algebra F K] [TopologicalSpace G] {L : Levi k n}
  {D : Parabolic G}

/-- The split matrix of the realized cocharacter at `-1`. -/
theorem read_eval_neg_one (h : A.Realizes L D F) (x : L.splitCenter) :
    A.read (eval h x (-1) : G) = torus k K x.val (-1) := by
  rw [(represents_eval h x).1]
  congr 1
  ext
  simp

/-- The value at `-1` has order dividing two. -/
theorem eval_neg_one_sq (h : A.Realizes L D F) (x : L.splitCenter) :
    eval h x (-1) ^ 2 = 1 := by
  rw [← map_pow, neg_one_sq, map_one]

end Frame

/-- The product law for the prescribed representatives, with the specified
inverse discrepancy for lifts of the full Levis. -/
theorem productLaw : ProductStatement.{u, v, w} := by
  intro k n F _ K _ _ _ G _ _ A L M N D h hM hN a b ha hb
  obtain ⟨-, -, hdef⟩ := centralLattice k n L M N h.2.1 hM hN a b ha hb
  let x : L.splitCenter := ⟨defect k a b, hdef⟩
  have hraw : ∀ g f j : G, A.read g = matrix k K a → A.read f = matrix k K b →
      A.read j = matrix k K (b.comp a) → f * g = j * (Frame.eval h x (-1) : G) := by
    intro g f j hg hf hj
    apply h.1.1
    rw [h.1.2.2, h.1.2.2, hg, hf, hj, Frame.read_eval_neg_one]
    exact matrixProduct.{v} k n K a b ha.1 hb.1
  refine ⟨fun ha' hb' fa fb => ⟨ha'.comp hb', fa.comp fb⟩, ?_, ?_⟩
  · intro g f j hg hf hj
    exact ⟨x, rfl, hraw g f j hg hf hj, (Frame.represents_eval h x).2.2,
      Frame.eval_neg_one_sq h x⟩
  · intro E H l₁ l₂ l₃ h₁ h₂ h₃
    have hz := hraw l₁.rep l₂.rep l₃.rep h₁ h₂ h₃
    refine ⟨{ x := x
              sum_eq := rfl
              p := ⟨(Frame.eval h x (-1))⁻¹,
                Subgroup.inv_mem _ (Frame.represents_eval h x).2.2, ?_⟩
              inv_eq := inv_inv _
              square := ?_ }⟩
    · rw [hz, Subgroup.coe_inv, mul_inv_cancel_right]
    · rw [inv_pow, Frame.eval_neg_one_sq, inv_one]

end Langlands.Endoscopy.ClassicalTits
