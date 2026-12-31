import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenPullback
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenDual
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenDescent
import Langlands.Endoscopy.Classical.TitsEvenRangeProof
import Langlands.Endoscopy.Classical.TitsEvenWingProof

/-! # Pinned lifts of relative permutations of widened type D flags -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open ClassicalTits ClassicalAdjoint Langlands.Shimura Langlands.RealReductive
open ClassicalTits.Even (Corresponds)
open ClassicalTits.Even.ArchChart
open EvenOrthogonal (Cuts StandardFlag)
open scoped Classical

namespace EvenLift

variable {m : ℕ} {c d : Cuts m} {a : Signed (m+1)}

/-- The cut labels of the matrix flag coincide with the labels of its dual level. -/
theorem labels_evenLevel (c : Cuts m) (s : Bool) :
    labels (evenLevel c s) = SplitBC.cutLabel .sp c.widen := by
  funext i
  change -exponent .even (Even.Geometry.raw c.widen) i = _
  rw [Even.Geometry.raw_exp, neg_neg]

theorem descends_evenLevel (c : Cuts m) : Descends (evenLevel c false) := by
  refine ⟨rfl, ?_⟩
  funext i
  change (swapLast (m+1)).act (Even.Geometry.raw c.widen) i = Even.Geometry.raw c.widen i
  rw [Even.Chart.swapLast_act]
  split
  · rename_i h
    have hi : c.widen.last ≤ i.val := by
      rw [Cuts.last_widen]
      have := SplitBC.last_le c
      omega
    rw [(Even.Geometry.raw_zero _ _).mpr hi, neg_zero]
  · rfl

private theorem relative_cuts (u : ℝˣ) (e f : Cuts (m+1))
    (he : ∃ p : StandardFlag m u, Even.chartCuts p = e)
    (hf : ∃ p : StandardFlag m u, Even.chartCuts p = f)
    (h : (Even.Chart.plain u e).Relative (Even.Chart.plain u f) a) :
    ∃! b : BlockMap e f × ZMod 2, Corresponds b.1 b.2 a := by
  obtain ⟨p,rfl⟩ := he
  obtain ⟨q,rfl⟩ := hf
  exact Even.Chart.exists_unique_block (s := p) (t := q) h

private theorem widened_cuts (c : Cuts m) (u : ℝˣ) (hc : IsSquare u.val → c.last ≠ m) :
    ∃ p : StandardFlag m u, Even.chartCuts p = c.widen := by
  refine ⟨⟨c, none⟩, ?_⟩
  unfold Even.chartCuts
  apply ite_eq_right
  rintro (h|h)
  · cases h
  · exact hc h.1 h.2

private theorem plain_split (c : Cuts m) :
    Even.Chart.plain (1 : ℝˣ) c.widen = evenLevel c true := by
  simp [Even.Chart.plain, evenLevel]

private theorem nonsquare : ¬IsSquare ((-1 : ℝˣ).val) := by
  rintro ⟨x,hx⟩
  change (-1 : ℝ) = x * x at hx
  nlinarith [sq_nonneg x]

private theorem plain_nonsplit (c : Cuts m) :
    Even.Chart.plain (-1 : ℝˣ) c.widen = evenLevel c false := by
  unfold Even.Chart.plain
  rw [ite_eq_right nonsquare]
  rfl

theorem relative_split (hc : c.last ≠ m) (hd : d.last ≠ m)
    (h : (evenLevel c true).Relative (evenLevel d true) a) :
    ∃! b : BlockMap c.widen d.widen × ZMod 2, Corresponds b.1 b.2 a := by
  apply relative_cuts 1 _ _ (widened_cuts c 1 (fun _ => hc)) (widened_cuts d 1 (fun _ => hd))
  rwa [plain_split, plain_split]

theorem relative_nonsplit (h : (evenLevel c false).Relative (evenLevel d false) a) :
    ∃! b : BlockMap c.widen d.widen × ZMod 2, Corresponds b.1 b.2 a := by
  apply relative_cuts (-1) _ _ (widened_cuts c (-1) (fun h => (nonsquare h).elim))
    (widened_cuts d (-1) (fun h => (nonsquare h).elim))
  rwa [plain_nonsplit, plain_nonsplit]

theorem split_matrix (F : Type) [RCLike F] (z : ZMod 2) (a : Signed (m+1)) :
    representative F true z a = (splitTits F a).val := by
  unfold representative Even.Chart.changeLast
  by_cases hz : z = 0
  · rw [ite_eq_left hz, ite_eq_left hz, one_mul]
    rfl
  rw [ite_eq_right hz, ite_eq_right hz]
  apply Units.ext
  have hs : (reflection m true F).val = matrix .even F (swapLast (m+1)) :=
    Even.RootChange.swapMatrix_val
  rw [Units.val_mul, hs]
  change matrix .even F (swapLast (m+1)) *
    (Even.Chart.mono F ((swapLast (m+1)).comp a)).val = (Even.Chart.mono F a).val
  rw [Even.Chart.mono_val, Even.Chart.mono_val,
    Even.RootChange.swapLast_mul_matrix, Even.Chart.swapLast_comp_swapLast]

theorem nonsplit_matrix {B : BlockMap c.widen d.widen} {z : ZMod 2}
    (ha : Corresponds B z a) (hf : a.perm (Fin.last m) = Fin.last m) :
    representative ℝ false z a = (nonsplitTits hf).val := by
  have hl : c.widen.last ≤ (Fin.last m).val := by
    rw [Cuts.last_widen, Fin.val_last]
    exact SplitBC.last_le c
  have he : a.flip (Fin.last m) = true ↔ z ≠ 0 := by
    simpa using (ha.2.2.2 (Fin.last m) hl).2
  unfold representative Even.Chart.changeLast nonsplitTits
  by_cases hz : z = 0
  · have hu : a.flip (Fin.last m) = false := Bool.eq_false_iff.mpr (fun h => he.mp h hz)
    rw [ite_eq_left hz, ite_eq_left hz, one_mul, dite_eq_left hu]
    rfl
  have hu : a.flip (Fin.last m) ≠ false := by rw [he.mpr hz]; decide
  rw [ite_eq_right hz, ite_eq_right hz, dite_eq_right hu]
  rfl

/-- The connected Levi pullback with both its ambient representative and block map specified. -/
def HasBlockPullback (c d : Cuts m) (s : Bool) {F : Type} [RCLike F]
    [IsModuleTopology ℝ (evenMat m F)]
    (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m F)).IsPositive)
    (hr : s = false → ∀ x : F, star x = x) (a : Signed (m+1)) (w : evenO m s F) : Prop :=
  ∃ (B : BlockMap c.widen d.widen) (z : ZMod 2) (ha : Corresponds B z a),
    ∃ γ : (specialFlag m s F hp (SplitBC.cutLabel .sp d.widen) (evenPerm_widen m s d)).pair.leviSubgroup
      →ₜ* (specialFlag m s F hp (SplitBC.cutLabel .sp c.widen) (evenPerm_widen m s c)).pair.leviSubgroup,
    (∀ q, (γ q).val.val = w.val⁻¹ * q.val.val * w.val) ∧
    PinnedBlocks.PullsBack B (evenLeviEquiv c s hp hr) (evenLeviEquiv d s hp hr)
      (1 : F ≃ₐ[F] F) (one_mul 1) (residual F s z (congrArg (m - ·) ha.1)) γ

end EvenLift

open EvenLift

variable {m : ℕ} {c d : Cuts m} {a : Signed (m+1)}

theorem splitLift_pullsBack (F : Type) [RCLike F] [IsModuleTopology ℝ (evenMat m F)]
    (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m F)).IsPositive)
    (hc : c.last ≠ m) (hd : d.last ≠ m) (h : (evenLevel c true).Relative (evenLevel d true) a) :
    HasBlockPullback c d true hp (by simp) a (splitLift F hp h).rep := by
  obtain ⟨⟨B,z⟩, ha, -⟩ := relative_split hc hd h
  obtain ⟨γ,hγ,hb⟩ := evenTits_pullsBack hp (s := true) (by simp) (c := c) (d := d) ha
  refine ⟨B,z,ha,γ,?_,hb⟩
  intro q
  rw [hγ, split_matrix]
  rfl

local notation "posR" => isPositive_ofStar_realMatrix _

theorem nonsplitLift_pullsBack (h : (evenLevel c false).Relative (evenLevel d false) a) :
    HasBlockPullback c d false posR (fun _ _ => rfl) a
      (nonsplitLift (descends_evenLevel c) (descends_evenLevel d) h).rep := by
  obtain ⟨⟨B,z⟩, ha, -⟩ := relative_nonsplit h
  obtain ⟨γ,hγ,hb⟩ := evenTits_pullsBack posR (s := false) (fun _ _ => rfl) (c := c) (d := d) ha
  refine ⟨B,z,ha,γ,?_,hb⟩
  intro q
  rw [hγ, nonsplit_matrix (c := c) (d := d) ha (fixes_last (descends_evenLevel c) (descends_evenLevel d) h)]
  rfl

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
