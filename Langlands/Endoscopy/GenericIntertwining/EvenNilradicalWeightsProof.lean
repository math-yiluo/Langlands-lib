import Langlands.Endoscopy.GenericIntertwining.EvenNilradicalWeights
import Langlands.Endoscopy.GenericIntertwining.StandardNilradicalWeightsProof
import Langlands.Endoscopy.Classical.TitsEvenBasedProof

/-! # Nilradical weights in even orthogonal split coordinates -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.ArthurNormalization

open ClassicalTits ClassicalWeight ClassicalTits.Even ClassicalTits.Even.Geometry
open EvenOrthogonal (StandardFlag)
open EvenOrthogonal.MatrixModel hiding Coord turn
open SelfDualBlocks
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints _root_.Matrix Classical

universe u v

namespace EvenWeights

attribute [local implicit_reducible] Kind.dim SplitBC.size
attribute [local instance] SplitBC.padic_charZero

variable {m : ℕ} {K : Type v} [Field K]

private def Respects {ι : Type} (a b : ι → ℤ) (X : Matrix ι ι K) : Prop :=
  ∀ i j, X i j ≠ 0 → b j ≤ a i

private lemma respects_mul {ι : Type} [Fintype ι] {a b c : ι → ℤ} {X Y : Matrix ι ι K}
    (hx : Respects a b X) (hy : Respects b c Y) : Respects a c (X * Y) := by
  intro i j h
  rw [Matrix.mul_apply] at h
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (hy k j (right_ne_zero_of_mul hk)).trans (hx i k (left_ne_zero_of_mul hk))

private lemma respects_of_diag [CharZero K] {x y : ClassicalTits.Lattice (m+1)} {P : MatGL (m+1) K}
    (h : P * diag K y (two K) = diag K x (two K) * P) :
    Respects (exponent .even x) (exponent .even y) P.val := by
  intro i j hn
  have e := congrArg (fun z : MatGL (m+1) K => z.val i j) h
  simp only [Units.val_mul, diag_val, torus, Matrix.diagonal_mul, Matrix.mul_diagonal,
    two, Units.val_mk0] at e
  rw [mul_comm (P.val i j)] at e
  exact (two_inj (K := K) (mul_right_cancel₀ hn e)).le

section MatrixTest

variable [CharZero K] {F : Type u} [Field F] [CharZero F] [Algebra F K] {d : Fˣ} {r : K}

/-- Conjugation by the change of basis transports both the parabolic filtration
and the level. This calculation applies on either component. -/
private theorem parabolic_iff (hr : r ^ 2 = algebraMap F K d) (s : StandardFlag m d)
    (g : MatGL (m+1) F) :
    g ∈ Aubert.General.conjugateSubgroup (basis s)
        ((shape (SplitBC.cutLabel .sp (cells s))).parabolic F) ↔
    Respects (exponent .even (level s r).level) (exponent .even (level s r).level)
      (readGL hr g).val := by
  let x := (level s r).level
  let y := raw (cells s)
  let P := (splitting m d r hr)⁻¹ * bc K (basis s)
  let B := (basis s)⁻¹ * g * basis s
  have hP : P * diag K y (two K) = diag K x (two K) * P := level_basis hr s
  have hQ : P⁻¹ * diag K x (two K) = diag K y (two K) * P⁻¹ := by
    rw [← mul_inv_eq_iff_eq_mul.mpr hP, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
  have hg : P * bc K B * P⁻¹ = readGL hr g := by
    unfold P B readGL
    rw [map_mul, map_mul, map_inv]
    group
  have hb : P⁻¹ * readGL hr g * P = bc K B := by rw [← hg]; group
  rw [Aubert.General.mem_conjugateSubgroup, mem_parabolic_iff _ (SplitBC.cutLabel_monotone _)]
  have hB : IsUpper (SplitBC.cutLabel .sp (cells s)) B.val ↔
      Respects (exponent .even y) (exponent .even y) (bc K B).val := by
    have nz (i j : I (m+1)) : (bc K B).val i j ≠ 0 ↔ B.val i j ≠ 0 :=
      map_ne_zero_iff _ (algebraMap F K).injective
    constructor
    · intro h i j hn
      rw [raw_exp, raw_exp, neg_le_neg_iff]
      exact le_of_not_gt fun hlt => (nz i j).mp hn (h i j hlt)
    · intro h i j hlt
      by_contra hn
      have he := h i j ((nz i j).mpr hn)
      rw [raw_exp, raw_exp, neg_le_neg_iff] at he
      exact hlt.not_ge he
  rw [hB]
  constructor
  · intro h
    rw [← hg, Units.val_mul, Units.val_mul]
    exact respects_mul (respects_mul (respects_of_diag hP) h) (respects_of_diag hQ)
  · intro h
    rw [← hb, Units.val_mul, Units.val_mul]
    exact respects_mul (respects_mul (respects_of_diag hQ) h) (respects_of_diag hP)

end MatrixTest

section Probe

private abbrev Idx := EvenOrthogonal.MatrixModel.Coord
private abbrev Mat (m : ℕ) (K : Type*) := Matrix (Idx m) (Idx m) K

variable (K)

private def shear (i j : Idx m) : Mat m K :=
  1 + (Matrix.single i j 1 - Matrix.single j.rev i.rev 1)

private def probe (i j : Idx m) : Mat m K :=
  1 + Matrix.single i j 1 + Matrix.single i j.rev 1 -
    Matrix.single j.rev i.rev 1 - Matrix.single j i.rev 1 - Matrix.single i i.rev 1

private lemma gram_left (A : Mat m K) (x y : Idx m) :
    ((splitGram m : MatGL (m+1) K).val * A) x y = A x.rev y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single x.rev]
  · simp [splitGram, monomial_apply]
  · intro z _ hz
    have e : x ≠ z.rev := fun h => hz (by rw [h, Fin.rev_rev])
    simp [splitGram, monomial_apply, e]
  · simp

private lemma gram_right (A : Mat m K) (x y : Idx m) :
    (A * (splitGram m : MatGL (m+1) K).val) x y = A x y.rev := by
  rw [Matrix.mul_apply, Finset.sum_eq_single y.rev]
  · simp [splitGram, monomial_apply]
  · intro z _ hz
    simp [splitGram, monomial_apply, hz]
  · simp

private lemma shear_gram {i j : Idx m} (hij : i ≠ j) (hi : i.rev ≠ i) (hj : j ≠ j.rev) :
    (shear K i j)ᵀ * (splitGram m : MatGL (m+1) K).val * shear K i j =
      (splitGram m : MatGL (m+1) K).val := by
  let N : Mat m K := Matrix.single i j 1 - Matrix.single j.rev i.rev 1
  let J := (splitGram m : MatGL (m+1) K).val
  have he : Nᵀ * J = -(J * N) := by
    ext x y
    rw [Matrix.neg_apply, gram_left, gram_right, Matrix.transpose_apply]
    have ex (a b : Idx m) : a = b.rev ↔ a.rev = b := by
      constructor <;> intro h
      · rw [h, Fin.rev_rev]
      · rw [← h, Fin.rev_rev]
    simp only [N, Matrix.sub_apply, Matrix.single_apply, ex, Fin.rev_rev, neg_sub]
    grind
  have hn : N * N = 0 := by
    simp only [N, sub_mul, mul_sub,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
      Matrix.single_mul_single_of_ne _ _ _ _ hj,
      Matrix.single_mul_single_of_ne _ _ _ _ hi,
      Matrix.single_mul_single_of_ne _ _ _ _ (show i.rev ≠ j.rev from fun e => hij (Fin.rev_injective e)), sub_self]
  change (1 + N)ᵀ * J * (1 + N) = J
  rw [Matrix.transpose_add, Matrix.transpose_one, add_mul, one_mul, he, mul_add, mul_one,
    add_mul, neg_mul, mul_assoc, hn, mul_zero, neg_zero, add_zero, add_assoc, neg_add_cancel,
    add_zero]

private lemma probe_gram {i j : Idx m} (hij : i < j) (hj : j < j.rev) :
    (probe K i j)ᵀ * (splitGram m : MatGL (m+1) K).val * probe K i j =
      (splitGram m : MatGL (m+1) K).val := by
  have hr := Fin.rev_lt_rev.mpr hij
  have hi := (hij.trans (hj.trans hr)).ne'
  have he : probe K i j = shear K i j * shear K i j.rev := by
    simp only [probe, shear, Fin.rev_rev, add_mul, mul_add, one_mul, mul_one,
      sub_mul, mul_sub, Matrix.single_mul_single_of_ne _ _ _ _ hij.ne',
      Matrix.single_mul_single_of_ne _ _ _ _ hi,
      Matrix.single_mul_single_of_ne _ _ _ _ (hj.trans hr).ne',
      Matrix.single_mul_single_same, one_mul]
    abel
  rw [he, Matrix.transpose_mul, mul_assoc, mul_assoc, ← mul_assoc ((shear K i j)ᵀ),
    ← mul_assoc _ (shear K i j) _, shear_gram K hij.ne hi hj.ne, ← mul_assoc]
  exact shear_gram K (hij.trans hj).ne hi (by rw [Fin.rev_rev]; exact hj.ne')

private lemma probe_support {i j x y : Idx m} (hn : probe K i j x y ≠ 0) :
    x = y ∨ (x = i ∧ y = j) ∨ (x = i ∧ y = j.rev) ∨ (x = j.rev ∧ y = i.rev) ∨
      (x = j ∧ y = i.rev) ∨ (x = i ∧ y = i.rev) := by
  simp only [probe, Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply,
    Matrix.one_apply] at hn
  grind

private lemma probe_det {i j : Idx m} (hij : i < j) (hj : j < j.rev) :
    (probe K i j).det = 1 := by
  have hr := Fin.rev_lt_rev.mpr hij
  have hu : (probe K i j).IsUpperTriangular := by
    intro x y hxy
    by_contra hn
    have hs := probe_support K hn
    change y < x at hxy
    grind
  rw [Matrix.det_of_isUpperTriangular hu]
  apply Finset.prod_eq_one
  intro x _
  simp only [probe, Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply, Matrix.one_apply_eq]
  grind

private lemma probe_entries {i j : Idx m} (hij : i < j) (hj : j < j.rev) :
    probe K i j i j ≠ 0 ∧ probe K i j i j.rev ≠ 0 := by
  have hr := Fin.rev_lt_rev.mpr hij
  simp only [probe, Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply, Matrix.one_apply]
  grind

private lemma probe_swap {i j : Idx m} (hij : i < j) (hj : j < j.rev) :
    (swapMatrix m : MatGL (m+1) K).val * probe K i j =
      probe K i j * (swapMatrix m : MatGL (m+1) K).val := by
  let e := Equiv.swap (mid m) (mid' m)
  have he (x : Idx m) : e (e x) = x := Equiv.swap_apply_self _ _ x
  have es (x y : Idx m) : x = e y ↔ e x = y :=
    ⟨fun a => by rw [a, he], fun a => by rw [← a, he]⟩
  have h₁ : e i = i ∧ e i.rev = i.rev := by
    rw [Fin.lt_def, Fin.val_rev] at hj
    rw [Fin.lt_def] at hij
    constructor <;> apply Equiv.swap_apply_of_ne_of_ne <;>
      simp only [Ne, Fin.ext_iff, Fin.val_rev, val_mid, val_mid', Idx,
        EvenOrthogonal.MatrixModel.Coord, SplitBC.size] at * <;> omega
  have h₂ : (e j = j ∧ e j.rev = j.rev) ∨ (e j = j.rev ∧ e j.rev = j) := by
    by_cases h : j = mid m
    · right
      rw [h, rev_mid]
      exact ⟨Equiv.swap_apply_left _ _, Equiv.swap_apply_right _ _⟩
    left
    rw [Fin.lt_def, Fin.val_rev] at hj
    constructor <;> apply Equiv.swap_apply_of_ne_of_ne <;>
      simp only [Ne, Fin.ext_iff, Fin.val_rev, val_mid, val_mid', Idx,
        EvenOrthogonal.MatrixModel.Coord, SplitBC.size] at * <;> omega
  have hinv (x y : Idx m) : probe K i j (e x) (e y) = probe K i j x y := by
    simp only [probe, Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply,
      Matrix.one_apply, es, he, h₁.1, h₁.2]
    rcases h₂ with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a, b]
    abel
  ext x y
  have hleft : ((swapMatrix m : MatGL (m+1) K).val * probe K i j) x y =
      probe K i j (e x) y := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (e x)]
    · simp [swapMatrix, monomial_apply, e]
    · intro z _ hz
      have hn : x ≠ e z := fun a => hz ((es x z).mp a).symm
      simp [swapMatrix, monomial_apply, e] at hn ⊢
      exact fun h => (hn h).elim
    · simp
  rw [hleft, mul_swap]
  exact (congrArg (fun z => probe K i j (e x) z) (he y).symm).trans (hinv x (e y))

private lemma probe_map {F : Type u} [Field F] [Algebra F K] (i j : Idx m) :
    (probe F i j).map (algebraMap F K) = probe K i j := by
  ext x y
  simp [probe, Matrix.single_apply, Matrix.one_apply]

end Probe

private theorem probe_respects {L : Levi .even (m+1)} (h : L.Standard)
    {i j : Fin (m+1)} (hij : i < j) :
    Respects (exponent .even L.level) (exponent .even L.level)
      (probe K (left .even i) (left .even j)) := by
  have hd := h.1 _ (Coroot.positive_iff.mpr (.inl ⟨i, j, hij, rfl⟩))
  have hs := h.1 _ (Coroot.positive_iff.mpr (.inr (.inl ⟨by decide, i, j, hij, rfl⟩)))
  simp only [axis, sub_dotProduct, add_dotProduct, single_dotProduct, one_mul] at hd hs
  intro x y hn
  rcases probe_support K hn with e | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · exact le_of_eq (congrArg (exponent .even L.level) e.symm)
  all_goals
    subst x y
    simp only [exponent_left, exponent_rev_left .even (by decide)]
    omega

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {d : F.Carrierˣ}
  [CharZero K] [Algebra F.Carrier K] {r : K}

private theorem probe_point (hr : r ^ 2 = algebraMap F.Carrier K d) {i j : Idx m}
    (hij : i < j) (hj : j < j.rev) :
    ∃ g : points m d, (frame m d r hr).read g = probe K i j := by
  let X := Matrix.GeneralLinearGroup.mkOfDetNeZero (probe F.Carrier i j)
    (by rw [probe_det F.Carrier hij hj]; exact one_ne_zero)
  have hx : (bc K X).val = probe K i j := probe_map K (F := F.Carrier) i j
  rw [← hx]
  apply descend hr X
  · constructor
    · rw [twist_eq_self_iff, hx]
      exact probe_gram K hij hj
    · rw [MonoidHom.mem_ker]
      apply Units.ext
      rw [Matrix.GeneralLinearGroup.val_det_apply, hx, probe_det K hij hj]
      rfl
  · intro _
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, hx]
    exact probe_swap K hij hj

private theorem dominant (hr : r ^ 2 = algebraMap F.Carrier K d) (s : StandardFlag m d)
    (y : ClassicalTits.Lattice (m+1))
    (hy : NonnegativeOn (frame m d r hr) (standardParabolic F s).P y) :
    ∀ q ∈ positive .even (m+1), 0 ≤ dotProduct q y := by
  have hp (i j : Fin (m+1)) (hij : i < j) : y j ≤ y i ∧ - y j ≤ y i := by
    have h : (left .even i : Idx m) < left .even j := hij
    have hj : (left .even j : Idx m) < (left .even j).rev := by
      rw [Fin.lt_def, Fin.val_rev]
      simp only [left, Kind.dim]
      omega
    obtain ⟨g, hg⟩ := probe_point F hr h hj
    have hm : g ∈ (standardParabolic F s).P := by
      apply (parabolic_iff hr s g.val).mpr
      change Respects _ _ ((frame m d r hr).read g)
      rw [hg]
      exact probe_respects (level_standard F s r) hij
    have e := hy g hm
    rw [hg] at e
    obtain ⟨he, hf⟩ := probe_entries K h hj
    have ha := e (left .even i) (left .even j) he
    have hb := e (left .even i) (left .even j).rev hf
    rw [exponent_left, exponent_left] at ha
    rw [exponent_rev_left _ (by decide), exponent_left] at hb
    exact ⟨ha, hb⟩
  intro q hq
  rcases Coroot.positive_iff.mp hq with ⟨i,j,h,rfl⟩ | ⟨_,i,j,h,rfl⟩ | ⟨e,_⟩ | ⟨e,_⟩ <;> try cases e
  all_goals
    have := hp i j h
    simp only [axis, sub_dotProduct, add_dotProduct, single_dotProduct, one_mul]
    omega

private theorem stable_M (s : StandardFlag m d) :
    (standardParabolic F s).M = (standardParabolic F (stableFlag s)).M := by
  unfold stableFlag
  split
  · rename_i h
    rcases s with ⟨c, _ | w⟩
    · rfl
    exact wing_same F c h w
  · rfl

private theorem stable_center (hr : r ^ 2 = algebraMap F.Carrier K d) (s : StandardFlag m d) :
    (fullLevel s r).splitCenter = (level (stableFlag s) r).splitCenter := by
  let A := frame m d r hr
  have hc (t : StandardFlag m d) (x : ClassicalTits.Lattice (m+1)) : x ∈ (level t r).splitCenter ↔
      ∃ c : F.Carrierˣ →* (standardParabolic F t).M, A.Represents (standardParabolic F t) F.Carrier x c := by
    have h := Even.geometry F m d K r hr t
    exact ⟨fun hx => h.1.2.2 ⟨x, hx⟩, h.2.1 x⟩
  ext x
  change x ∈ (level s r).splitCenter ↔ x ∈ (level (stableFlag s) r).splitCenter
  rw [hc, hc]
  let W (M : Subgroup (points m d)) := ∃ c : F.Carrierˣ →* M,
    (∀ t, A.read (c t : points m d) = torus .even K x (Units.map (algebraMap F.Carrier K).toMonoidHom t)) ∧
    (∀ t, (c t : points m d) ∈ A.connected ∧
      ∀ z : M, (z : points m d) ∈ A.connected → Commute (c t) z) ∧
      c (-1) ∈ Subgroup.center M
  exact iff_of_eq (congrArg W (stable_M F s))

omit [CharZero K] in
private theorem change_center {G : Type*} [Group G] {A : Frame .even (m+1) K G}
    {L M : Levi .even (m+1)} {H : Subgroup G} (h : L.splitCenter = M.splitCenter)
    (he : nilradicalWeights A M H = positiveWeights M) :
    nilradicalWeights A L H = positiveWeights L := by
  have e : restrict L = restrict M := by
    ext x y
    simp only [restrict, h]
  have ep : PositiveOn A L H = PositiveOn A M H := by
    funext x
    simp only [PositiveOn, h]
  simpa only [nilradicalWeights, positiveWeights, ep, e] using he

theorem special_nilradicalWeights (hr : r ^ 2 = algebraMap F.Carrier K d) (s : StandardFlag m d) :
    nilradicalWeights (frame m d r hr) (level s r) (standardParabolic F s).P =
      positiveWeights (level s r) := by
  apply nilradicalWeights_of_dominant (level_standard F s r)
  · exact fun g hg => (parabolic_iff hr s g.val).mp hg
  exact fun y _ => dominant F hr s y

theorem full_nilradicalWeights (hr : r ^ 2 = algebraMap F.Carrier K d) (s : StandardFlag m d) :
    nilradicalWeights (fullFrame m d r hr) (fullLevel s r) (fullP s) =
      positiveWeights (fullLevel s r) := by
  apply change_center (stable_center F hr s)
  apply nilradicalWeights_of_dominant (level_standard F (stableFlag s) r)
  · exact fun g hg => (parabolic_iff hr (stableFlag s) g.val).mp hg
  intro y _ hy
  apply dominant F hr (stableFlag s) y
  exact fun g hg => hy ⟨g.val, g.property.1⟩ hg

end EvenWeights

end Langlands.Endoscopy.GenericIntertwining.ArthurNormalization

namespace Langlands.Endoscopy.GenericIntertwining

open ArthurNormalization.EvenWeights

universe u v

theorem evenNilradicalWeights : EvenNilradicalWeightsStatement.{u,v} := by
  intro p _ F m d K _ _ _ r hr s
  exact ⟨special_nilradicalWeights F hr s, full_nilradicalWeights F hr s⟩

end Langlands.Endoscopy.GenericIntertwining
