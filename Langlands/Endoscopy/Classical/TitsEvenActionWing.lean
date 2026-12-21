import Langlands.Endoscopy.Classical.TitsEvenActionCharts

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits.Even.Chart

open EvenOrthogonal
open EvenOrthogonal.MatrixModel (standardParabolic wingBasis wingMap wingMap_apply mid mid'
  mid_ne_mid' rev_mid coord)
open EvenOrthogonal.MatrixModel.Comparison (transport transport_single coord_inl_none coord_inr_none
  toLin'_rep_comp rep coord_inl_ne_mid coord_inl_ne_mid' coord_inr_ne_mid coord_inr_ne_mid')
open SplitBC.LeviBlocks
open Tempered Tempered.EvenSignedLift
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u

variable {m : ℕ} {K : Type u} [Field K] [CharZero K] {d : Kˣ} (c : Cuts m)
  (w : {w : K // w^2 = d.val})

def wingCell : Wing.J c → SplitBC.LeviBlocks.Coord .sp c.finish :=
  Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)

def wingPos : Wing.J c ≃ J (m+1) := by
  refine Equiv.ofBijective (cellPos c.finish ∘ wingCell c)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩)
  · apply Function.Injective.comp (cellPos_injective c.finish)
    rintro (i|i) (j|j) h <;> simp [wingCell] at h ⊢ <;> exact h
  · simp only [Wing.J, Fintype.card_sum, Wing.card_I, J, SplitBC.Index, Fintype.card_fin, SplitBC.size, two_mul]

omit [CharZero K] in
theorem wing_gl (x : c.finish.Blocks K) (i j : Wing.J c) :
    (glPart c.finish x).val (wingPos c i) (wingPos c j) = diag x i j := by
  refine (leviHom_apply (b := .sp) c.finish x 1 (wingCell c i) (wingCell c j)).trans ?_
  cases i <;> cases j <;> rfl

omit [CharZero K] in
theorem wing_single {j : J (m+1)} (h : j ≠ mid m) (h' : j ≠ mid' m) :
    wingMap m w.val (Pi.single j 1) = Pi.single j 1 := by
  funext i
  simp only [wingMap_apply, Pi.single_apply, Ne.symm h, Ne.symm h', ↓reduceIte]
  split_ifs <;> subst_vars <;> simp_all

theorem wing_axis (j : Wing.J c) :
    wingMap m w.val (Pi.single (wingPos c j) 1) = transport m K (Wing.basis c w j) := by
  rw [Wing.basis_eq]
  cases j with
  | inl i =>
    change wingMap m w.val (Pi.single (SplitBC.blockPos .sp c.finish i.1 i.2) 1) =
      transport m K (Cuts.leftAxis m w.val (Wing.pos c i))
    unfold Cuts.leftAxis
    split
    · rename_i h
      rw [transport_single]
      exact wing_single w (coord_inl_ne_mid ⟨_, h⟩) (coord_inl_ne_mid' ⟨_, h⟩)
    · rename_i h
      have he : SplitBC.blockPos .sp c.finish i.1 i.2 = mid m :=
        Fin.ext (le_antisymm (Wing.pos_le i) (le_of_not_gt h))
      rw [he, map_add, transport_single, transport_single, coord_inl_none, coord_inr_none]
      funext k
      by_cases hk : k = mid m
      · simp [wingMap_apply, hk, mid_ne_mid', (mid_ne_mid' m).symm]
      · simp [wingMap_apply, hk, Pi.single_apply, (mid_ne_mid' m).symm]
  | inr i =>
    change wingMap m w.val (Pi.single (SplitBC.blockPos .sp c.finish i.1 i.2).rev 1) =
      transport m K (Cuts.rightAxis m w.val (Wing.pos c i))
    unfold Cuts.rightAxis
    split
    · rename_i h
      have he : (SplitBC.blockPos .sp c.finish i.1 i.2).rev = coord m (.inr (some ⟨_, h⟩)) := by
        apply Fin.ext
        rw [Fin.val_rev]
        change 2 * (m+1) - (Wing.pos c i + 1) = 2*m+1-Wing.pos c i
        omega
      rw [transport_single, he]
      exact wing_single w (coord_inr_ne_mid _) (coord_inr_ne_mid' _)
    · rename_i h
      have he : SplitBC.blockPos .sp c.finish i.1 i.2 = mid m :=
        Fin.ext (le_antisymm (Wing.pos_le i) (le_of_not_gt h))
      rw [he, rev_mid, map_add, transport_single, transport_single, coord_inl_none, coord_inr_none]
      funext k
      by_cases hk : k = mid m
      · simp [wingMap_apply, hk, mid_ne_mid']
      · simp [wingMap_apply, hk, Pi.single_apply, mid_ne_mid']
        split_ifs <;> rfl

abbrev W (w : {w : K // w^2 = d.val}) (m : ℕ) : G (m+1) K :=
  wingBasis m w.val (Wing.root_ne w)

theorem W_apply (i : J (m+1)) (j : Wing.J c) :
    (W w m).val i (wingPos c j) = transport m K (Wing.basis c w j) i := by
  rw [← wing_axis, EvenOrthogonal.MatrixModel.wingBasis_apply]

theorem wing_matrix (g : EvenOrthogonal.full m d) (x : c.finish.Blocks K)
    (hg : Wing.rep c w g = diag x) : rep m d g * W w m = W w m * glPart c.finish x := by
  ext i j
  obtain ⟨j,rfl⟩ := (wingPos c).surjective j
  have h := LinearMap.congr_fun (toLin'_rep_comp g) (Wing.basis c w j)
  change Matrix.toLin' (rep m d g).val (transport m K (Wing.basis c w j)) =
    transport m K (g.val (Wing.basis c w j)) at h
  have hs : g.val (Wing.basis c w j) = ∑ k, diag x k j • Wing.basis c w k := by
    rw [← hg]
    simp only [Wing.rep_apply]
    exact ((Wing.basis c w).sum_repr _).symm
  rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply,
    ← Equiv.sum_comp (wingPos c) (fun k => (W w m).val i k * (glPart c.finish x).val k (wingPos c j))]
  simp only [W_apply, wing_gl]
  refine (congrFun h i).trans ?_
  rw [hs, map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {d₀ : F.Carrierˣ}
attribute [local instance] SplitBC.padic_charZero

variable {c c' : Cuts m} {u v : {w : F.Carrier // w^2 = d₀.val}}
  {e : c.finish.Blocks F.Carrier ≃ₜ* (standardParabolic F (EvenOrthogonal.Wing.flagWithWing c u)).M}
  {f : c'.finish.Blocks F.Carrier ≃ₜ* (standardParabolic F (EvenOrthogonal.Wing.flagWithWing c' v)).M}

theorem wing_chart (he : IsEvenWingChart F c u e) (x : c.finish.Blocks F.Carrier) :
    (e x).val.val * W u m = W u m * glPart c.finish x := by
  have hm : EvenOrthogonal.matrix (pull m d₀ (e x).val) =
      EvenOrthogonal.matrix (Wing.embed c u x).val := by
    ext i j
    rw [pull_entry, he]
    exact congrFun (Wing.embed_apply c u x (Pi.single j 1)).symm i
  have heq : pull m d₀ (e x).val = (Wing.embed c u x).val :=
    Subtype.ext (LinearEquiv.ext fun y => LinearMap.congr_fun (LinearMap.toMatrix'.injective hm) y)
  rw [← rep_pull, heq]
  exact wing_matrix c u _ x (wing_diag c u x)

theorem wing_conj (he : IsEvenWingChart F c u e) (hf : IsEvenWingChart F c' v f)
    {B : BlockMap c.finish c'.finish} {a : Signed (m+1)} (ha : BC.Corresponds B a) :
    WingConjugates F e f B (W v m * N F.Carrier a * (W u m)⁻¹) := by
  intro x
  have hs := wing_chart F he x
  have ht := wing_chart F hf (act B x)
  have h : (W u m)⁻¹ * (e x).val.val = glPart c.finish x * (W u m)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hs, mul_assoc, mul_inv_cancel, mul_one]
  rw [mul_inv_eq_iff_eq_mul, mul_assoc, h, ← mul_assoc, mul_assoc _ (N F.Carrier a),
    gl_intertwine F ha, ← mul_assoc, ← ht]
  simp only [act, mul_assoc]

end Langlands.Endoscopy.ClassicalTits.Even.Chart
