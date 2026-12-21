import Langlands.Endoscopy.Classical.TitsEvenFull
import Langlands.Endoscopy.Classical.TitsEvenFullComparisonProof
import Langlands.Endoscopy.Classical.TitsEvenGeometryProof
import Langlands.Endoscopy.Classical.TitsEvenEpsilonProof
import Langlands.Endoscopy.Classical.EvenOrthogonalLeviProof
import Langlands.Endoscopy.Classical.EvenOrthogonalParabolicComponentProof
import Langlands.Endoscopy.Classical.TitsPinningProof
import Langlands.Endoscopy.Classical.TitsCompatibilityProof
import Langlands.Endoscopy.Classical.TitsRootActionProof
import Langlands.Endoscopy.Classical.TitsProductProof

/-! # Realization and transport in the full even orthogonal group -/

noncomputable section
namespace Langlands.Endoscopy.ClassicalTits.Even

open GenericIntertwining
open EvenOrthogonal (StandardFlag)
open EvenOrthogonal.MatrixModel (points standardParabolic cells)
open EvenOrthogonal.MatrixModel.Comparison
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u v
namespace FullGeometry

variable {m : ℕ} {K : Type v} [Field K] [CharZero K]

private theorem valid (a : Signed (m + 1)) : a.valid .even := by simp [Signed.valid]

private theorem swap_act (x : Lattice (m + 1)) (i : Fin (m + 1)) :
    (swapLast (m + 1)).act x i = if i.val = m then -x i else x i := by
  simp [swapLast, Signed.act]

private theorem swap_twice (x : Lattice (m + 1)) :
    (swapLast (m + 1)).act ((swapLast (m + 1)).act x) = x := by
  ext i
  simp only [swap_act]
  split <;> simp

private theorem swap_positive {x : Lattice (m + 1)} (hx : x ∈ positive .even (m + 1)) :
    (swapLast (m + 1)).act x ∈ positive .even (m + 1) := by
  rcases Coroot.positive_iff.mp hx with ⟨i,j,h,rfl⟩ | ⟨_,i,j,h,rfl⟩ | ⟨h,_⟩ | ⟨h,_⟩
  · have hi : i.val ≠ m := by omega
    rw [map_sub, Coroot.act_axis, Coroot.act_axis]
    simp only [swapLast, Equiv.refl_apply, decide_eq_true_eq, Nat.succ.injEq, hi, ↓reduceIte]
    split
    · rw [sub_neg_eq_add]; exact Coroot.positive_iff.mpr (.inr (.inl ⟨by decide,i,j,h,rfl⟩))
    · exact Coroot.positive_iff.mpr (.inl ⟨i,j,h,rfl⟩)
  · have hi : i.val ≠ m := by omega
    rw [map_add, Coroot.act_axis, Coroot.act_axis]
    simp only [swapLast, Equiv.refl_apply, decide_eq_true_eq, Nat.succ.injEq, hi, ↓reduceIte]
    split
    · rw [← sub_eq_add_neg]; exact Coroot.positive_iff.mpr (.inl ⟨i,j,h,rfl⟩)
    · exact Coroot.positive_iff.mpr (.inr (.inl ⟨by decide,i,j,h,rfl⟩))
  · contradiction
  · contradiction

private theorem swap_outside (m : ℕ) : outside .even (swapLast (m+1)) := by
  have h : (swapLast (m+1)).flips = {Fin.last m} := by
    ext i
    simp [Signed.flips, swapLast, Fin.ext_iff]
  exact ⟨rfl, by rw [h, Finset.card_singleton]⟩

private theorem commute_swap (a : Signed (m + 1))
    (ha : ∀ i, i.val + 1 = m + 1 → a.perm i = i) :
    matrix .even K a * matrix .even K (swapLast (m + 1)) =
      matrix .even K (swapLast (m + 1)) * matrix .even K a := by
  have he : a.comp (swapLast (m+1)) = (swapLast (m+1)).comp a := by
    ext i
    · rfl
    have e : (a.perm i).val = m ↔ i.val = m := by
      change (a.perm i).val = (Fin.last m).val ↔ i.val = (Fin.last m).val
      rw [← Fin.ext_iff, ← Fin.ext_iff]
      exact ⟨fun h => a.perm.injective (h.trans (ha (Fin.last m) rfl).symm),
        fun h => by rw [h, ha (Fin.last m) rfl]⟩
    simp [Signed.comp, swapLast, e, Bool.xor_comm]
  have h₁ : returning .even (swapLast (m+1)) a = ∅ := by
    ext x
    simp only [returning, Finset.mem_filter, Finset.notMem_empty, iff_false]
    exact fun h => Coroot.neg_not_pos (swap_positive h.1) h.2.1
  have h₂ : returning .even a (swapLast (m+1)) = ∅ := by
    ext x
    simp only [returning, Finset.mem_filter, Finset.notMem_empty, iff_false]
    exact fun h => Coroot.neg_not_pos h.2.2 (by simpa using swap_positive h.2.1)
  rw [matrixProduct _ _ K _ _ (valid _) (valid _), matrixProduct _ _ K a _ (valid _) (valid _), he]
  simp [defect, h₁, h₂]

private theorem last_fixed {L M : Levi .even (m+1)} {a : Signed (m+1)}
    (ha : L.Relative M a)
    (h : a.act ((swapLast (m+1)).act (a.inverse.act M.level)) =
      (swapLast (m+1)).act M.level) :
    ∀ i, i.val + 1 = m + 1 → a.perm i = i := by
  intro i hi
  have hi' : i.val = m := by omega
  by_contra hn
  have hlt : a.perm i < i := by omega
  have hh : (a.perm i).val ≠ m := by omega
  have hni : a.perm.symm i ≠ i := fun h => hn ((congrArg a.perm h).symm.trans (a.perm.apply_symm_apply _))
  have hni' : (a.perm.symm i).val ≠ m := by omega
  have h₁ : M.level (a.perm i) = 0 := by
    have e := congrFun h (a.perm i)
    cases hf : a.flip i <;> simp [Signed.act, Signed.inverse, swapLast, hi', hh, hf] at e <;> omega
  have h₂ : M.level i = 0 := by
    have e := congrFun h i
    cases hf : a.flip (a.perm.symm i) <;>
      simp [Signed.act, Signed.inverse, swapLast, hi', hni', hf] at e <;> omega
  let ρ : Lattice (m+1) := fun j => ((m+1 : ℕ) : ℤ) - j.val
  have hpos (x) (hx : x ∈ M.pos) : 0 < dotProduct x (a.act ρ) := by
    rw [← ha.2.2] at hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    rw [Signed.dotProduct_act]
    exact Coroot.height_pos (Finset.mem_filter.mp hy).1
  have hd := hpos (axis (a.perm i) - axis i) (Finset.mem_filter.mpr
    ⟨Coroot.positive_iff.mpr (.inl ⟨_,_,hlt,rfl⟩), by simp [axis, sub_dotProduct, h₁, h₂]⟩)
  have hs := hpos (axis (a.perm i) + axis i) (Finset.mem_filter.mpr
    ⟨Coroot.positive_iff.mpr (.inr (.inl ⟨by decide,_,_,hlt,rfl⟩)),
      by simp [axis, add_dotProduct, h₁, h₂]⟩)
  simp only [axis, sub_dotProduct, add_dotProduct, single_dotProduct, one_mul, Signed.act,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, Equiv.symm_apply_apply, ρ] at hd hs
  split_ifs at hd hs <;> omega

section Field
variable {F : Type u} [Field F] [NeZero (2 : F)] {d : Fˣ} [Algebra F K]
  {r : K} (hr : r ^ 2 = algebraMap F K d)

include hr in
omit [NeZero (2 : F)] in
private theorem flip_level (s : StandardFlag m d) :
    (level s.flip r).level = (swapLast (m+1)).act (level s r).level := by
  ext i
  rw [swap_act]
  obtain ⟨c, _ | w⟩ := s
  · by_cases hi : i.val = m
    · have hz : SplitBC.cutLabel .sp c.widen (SplitBC.row .sp i) = 0 := by
        have h : c.widen.last ≤ m := SplitBC.last_le c
        have h₁ : m = (SplitBC.row .sp i).val := hi.symm
        have h₂ := SplitBC.two_mul_le_size .sp (m+1)
        rw [SplitBC.cutLabel, ite_eq_right (by omega), ite_eq_right (by rw [Fin.val_rev]; omega)]
      simp [level, StandardFlag.flip, cells, hz]
    · simp [level, StandardFlag.flip, cells, hi]
  · have hw : (algebraMap F K w.val) ^ 2 = r ^ 2 := by rw [← map_pow, w.property, hr]
    have hn : r ≠ -r := by
      intro e
      exact root_ne_zero hr ((mul_eq_zero.mp (show (2:K)*r = 0 by
        rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp e)).resolve_left two_ne_zero)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw with h | h <;>
      by_cases hi : i.val = m <;>
      simp [level, StandardFlag.flip, cells, Turned, hi, h, hn]

include hr in
omit [NeZero (2 : F)] in
/-- The last sign change is relative from the flipped standard flag to the original flag. -/
theorem flip_relative (s : StandardFlag m d) :
    (level s.flip r).Relative (level s r) (swapLast (m+1)) := by
  refine ⟨valid _, ?_, ?_⟩
  · intro x
    simp only [level]
    split <;> simp [Signed.act_identity]
  · ext x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨hp,hz⟩ := Finset.mem_filter.mp hy
      rw [flip_level hr] at hz
      exact Finset.mem_filter.mpr ⟨swap_positive hp, by
        rw [← swap_twice (level s r).level, Signed.dotProduct_act, hz]⟩
    · intro hx
      obtain ⟨hp,hz⟩ := Finset.mem_filter.mp hx
      exact ⟨_, Finset.mem_filter.mpr ⟨swap_positive hp, by
        rw [flip_level hr, Signed.dotProduct_act, hz]⟩, swap_twice x⟩

private theorem faithful (m : ℕ) : (fullFrame m d r hr).Faithful := by
  let f := (Matrix.GeneralLinearGroup.map (n := Fin (SplitBC.size .sp (m+1)))
    (algebraMap F K)).comp (fullPoints m d).subtype
  let b := MulAut.conj (splitting m d r hr)⁻¹
  let j := b.toMonoidHom.comp f
  have hj (g : fullPoints m d) : (fullFrame m d r hr).read g = (j g).val := by
    change _ = ((splitting m d r hr)⁻¹ * f g * ((splitting m d r hr)⁻¹)⁻¹).val
    rw [inv_inv]
    rfl
  refine ⟨?_, by rw [hj, map_one]; rfl, fun x y => by rw [hj, hj, hj, map_mul]; rfl⟩
  intro x y h
  rw [hj, hj] at h
  have e : f x = f y := b.injective (Units.ext h)
  exact Subtype.ext (Units.ext (Matrix.map_injective (algebraMap F K).injective
    (congrArg Units.val e)))

private def incl : points m d →* fullPoints m d :=
  Subgroup.inclusion (show points m d ≤ fullPoints m d from inf_le_left)

private theorem incl_mem (x : points m d) : incl x ∈ special m d := x.property

private theorem conj_special (g h : fullPoints m d) :
    g * h * g⁻¹ ∈ special m d ↔ h ∈ special m d := by
  have mem (x : fullPoints m d) : x ∈ special m d ↔ GeneralLinear.determinant x.val = 1 :=
    ⟨fun h => h.2, fun hx => ⟨x.property, hx⟩⟩
  rw [mem, mem, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_mul,
    map_inv, mul_comm (GeneralLinear.determinant g.val), mul_inv_cancel_right]

end Field

attribute [local instance] SplitBC.padic_charZero
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {d : F.Carrierˣ}
  [Algebra F.Carrier K] {r : K} (hr : r ^ 2 = algebraMap F.Carrier K d)
  {s t : StandardFlag m d} {D E : Parabolic (fullPoints m d)} {ε : fullPoints m d}

omit [CharZero K] in
private theorem ext_iff (s : StandardFlag m d) (r : K) :
    (fullLevel s r).extended = true ↔ s.wing = none ∨ s.cuts.last = m := by
  simp [fullLevel]

/-- Transfer the component decomposition and the wing exchange along the matrix comparison. -/
private theorem components (hc : FullComparisonStatement.{u}) (hε : ε.val.val = epsilonMatrix m)
    (s : StandardFlag m d) :
    (∀ x : points m d, incl x ∈ fullM s ↔ x ∈ (standardParabolic F s).M) ∧
    (∀ h ∈ fullM s, ∃ x ∈ (standardParabolic F s).M, h = incl x ∨
      (s.wing = none ∨ s.cuts.last = m) ∧ h = incl x * ε) ∧
    (∀ x : points m d, x ∈ (standardParabolic F s).M ↔
      ε * incl x * ε⁻¹ ∈ fullM s.flip) := by
  obtain ⟨e, he, heS, heε, heM⟩ := hc F m d
  have hinc (g : EvenOrthogonal.special m d) : incl (specialEquiv m d g) = e g.val := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    obtain ⟨i, rfl⟩ := (coordEquiv m).surjective i
    obtain ⟨j, rfl⟩ := (coordEquiv m).surjective j
    exact (rep_apply g.val i j).trans (he g.val i j).symm
  have heps : e (EvenOrthogonal.epsilon m d) = ε := Subtype.ext (Units.ext (heε.trans hε.symm))
  have hconn (q : StandardFlag m d) (g : EvenOrthogonal.special m d) :
      specialEquiv m d g ∈ (standardParabolic F q).M ↔ g.val ∈ q.connectedM := by
    rw [EvenOrthogonal.MatrixModel.standardParabolic_M, Subgroup.mem_map_equiv,
      MulEquiv.symm_apply_apply, Subgroup.mem_subgroupOf]
  have mem (q : StandardFlag m d) (g : EvenOrthogonal.full m d) :
      e g ∈ fullM q ↔ g ∈ q.levi := by
    rw [← (heM q).2, Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply]
  have part (q : StandardFlag m d) := EvenOrthogonal.parabolicComponentStatement F.Carrier m d q
  have base (q : StandardFlag m d) : q.levi ⊓ EvenOrthogonal.special m d = q.connectedM := by
    by_cases h : q.Stable
    · exact ((part q).2.2.2.1 h).2.2.1.1
    · rw [((part q).2.2.2.2 h).2.1, inf_eq_left.mpr (EvenOrthogonal.MatrixModel.connectedM_le_special F q)]
  have mem' (q : StandardFlag m d) (g : EvenOrthogonal.special m d) :
      e g.val ∈ fullM q ↔ g.val ∈ q.connectedM := by
    rw [mem, ← base q, Subgroup.mem_inf, and_iff_left g.property]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    obtain ⟨g,rfl⟩ := (specialEquiv m d).surjective x
    rw [hinc, mem', hconn]
  · intro h hh
    obtain ⟨g,rfl⟩ := e.surjective h
    rw [mem] at hh
    have dec : g ∈ s.connectedM ∨ (s.wing = none ∨ s.cuts.last = m) ∧
        ∃ y ∈ s.connectedM, g = y * EvenOrthogonal.epsilon m d := by
      by_cases hs : s.Stable
      · rw [and_iff_right ((part s).2.1.mp hs)]
        exact (((part s).2.2.2.1 hs).2.2.1.2.2 g).mp hh
      · exact .inl (by rwa [((part s).2.2.2.2 hs).2.1] at hh)
    have lift (y : EvenOrthogonal.full m d) (hy : y ∈ s.connectedM) :
        ∃ x ∈ (standardParabolic F s).M, e y = incl x :=
      ⟨specialEquiv m d ⟨y,hy.1.1⟩, (hconn s _).mpr hy, (hinc ⟨y,hy.1.1⟩).symm⟩
    rcases dec with hg | ⟨hs,y,hy,rfl⟩
    · obtain ⟨x,hx,ex⟩ := lift g hg
      exact ⟨x,hx,.inl ex⟩
    · obtain ⟨x,hx,ex⟩ := lift y hy
      exact ⟨x,hx,.inr ⟨hs, by rw [map_mul, ex, heps]⟩⟩
  · intro x
    obtain ⟨g,rfl⟩ := (specialEquiv m d).surjective x
    let u := MulAut.conj (EvenOrthogonal.epsilon m d)
    have hu : u g.val ∈ EvenOrthogonal.special m d := by
      change EvenOrthogonal.det m d (_ * g.val * _) = 1
      rw [map_mul, map_mul, show EvenOrthogonal.det m d g.val = 1 from g.property,
        mul_one, map_inv, mul_inv_cancel]
    rw [hconn, hinc, ← heps, ← map_inv, ← map_mul, ← map_mul]
    apply Iff.trans _ (mem' s.flip ⟨u g.val,hu⟩).symm
    change g.val ∈ s.connectedM ↔ u g.val ∈ s.flip.connectedM
    rw [← (EvenOrthogonal.standardFlagStatement F.Carrier m d s).2.2.2.2.2.1]
    rw [Subgroup.mem_map_equiv]
    simp [u, mul_assoc]

private theorem special_range {h : fullPoints m d} (hh : h ∈ special m d) :
    ∃ x : points m d, h = incl x := ⟨⟨h.val,hh⟩,rfl⟩

omit [CharZero K] in
private theorem swap_neg_one (x : Lattice (m+1)) :
    torus .even K ((swapLast (m+1)).act x) (-1) = torus .even K x (-1) := by
  have neg (z : ℤ) : (-1 : K) ^ (-z) = (-1 : K) ^ z := by rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
  apply congrArg Matrix.diagonal
  funext i
  change (-1 : K) ^ exponent .even ((swapLast (m+1)).act x) i = (-1 : K) ^ exponent .even x i
  rcases coord_cases .even i with ⟨j,rfl⟩ | ⟨hk,j,rfl⟩ | ⟨h₁,h₂⟩
  · rw [exponent_left, exponent_left, swap_act]
    split <;> simp [neg]
  · rw [exponent_rev_left _ hk, exponent_rev_left _ hk, swap_act]
    split <;> simp [neg]
  · rw [exponent_middle _ _ _ h₁ h₂, exponent_middle _ _ _ h₁ h₂]

private theorem realizes (hc : FullComparisonStatement.{u}) (hε : ε.val.val = epsilonMatrix m)
    (he : (fullFrame m d r hr).read ε = matrix .even K (swapLast (m+1)))
    (hs : D.M = fullM s)
    (h : (frame m d r hr).Realizes (level s r) (standardParabolic F s) F.Carrier) :
    (fullFrame m d r hr).Realizes (fullLevel s r) D F.Carrier := by
  have hf := faithful hr m
  obtain ⟨hb,hd,-⟩ := components F hc hε s
  refine ⟨hf,h.2.1,?_⟩
  intro x
  let c := Frame.eval h x
  let j : (standardParabolic F s).M →* D.M :=
    (incl.comp (standardParabolic F s).M.subtype).codRestrict D.M
      (fun y => hs.symm ▸ (hb y.val).mpr y.property)
  have repr := Frame.represents_eval h x
  have comm (z : F.Carrierˣ) (y : points m d) (hy : y ∈ (standardParabolic F s).M) :
      Commute (incl (c z).val) (incl y) := by
    have e := (repr.2.1 z).2 ⟨y,hy⟩ (Subgroup.mem_top _)
    exact congrArg (fun w : (standardParabolic F s).M => incl w.val) e.eq
  refine ⟨j.comp c, repr.1, fun z => ⟨incl_mem _, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨w,hw⟩ := special_range F hy
    have hmem : y.val ∈ fullM s := hs ▸ y.property
    rw [hw] at hmem
    apply Subtype.ext
    change incl (c z).val * y.val = y.val * incl (c z).val
    rw [hw]
    exact (comm z w ((hb w).mp hmem)).eq
  · have ce : Commute (incl (c (-1)).val) ε := by
      have hread : (fullFrame m d r hr).read (incl (c (-1)).val) = torus .even K x.val (-1) :=
        Frame.read_eval_neg_one h x
      apply hf.1
      rw [hf.2.2, hf.2.2, hread, he, matrix_mul_torus (valid _), swap_neg_one]
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply Subtype.ext
    change y.val * incl (c (-1)).val = incl (c (-1)).val * y.val
    obtain ⟨w,hw,ew⟩ := hd y.val (hs ▸ y.property)
    rcases ew with e | ⟨-,e⟩
    · rw [e]; exact (comm _ w hw).symm.eq
    · rw [e]; exact ((comm _ w hw).mul_right ce).symm.eq

private theorem exhausts (hc : FullComparisonStatement.{u}) (hε : ε.val.val = epsilonMatrix m)
    (hs : D.M = fullM s)
    (h : (frame m d r hr).Exhausts (level s r) (standardParabolic F s) F.Carrier) :
    (fullFrame m d r hr).Exhausts (fullLevel s r) D F.Carrier := by
  have hb := (components F hc hε s).1
  rintro x ⟨c, hc'⟩
  let f : F.Carrierˣ →* points m d :=
    ((fullPoints m d).subtype.comp (D.M.subtype.comp c)).codRestrict (points m d)
      (fun z => (hc'.2.1 z).1)
  let j := f.codRestrict (standardParabolic F s).M fun z => (hb _).mp (hs ▸ (c z).property)
  have comm (z : F.Carrierˣ) (y : (standardParabolic F s).M) : Commute (j z) y := by
    let w : D.M := ⟨incl y.val, hs.symm ▸ (hb _).mpr y.property⟩
    have e := (hc'.2.1 z).2 w (incl_mem _)
    exact Subtype.ext (Subtype.ext (congrArg (fun a : D.M => a.val.val) e.eq))
  exact h x ⟨j,hc'.1,fun z => ⟨Subgroup.mem_top _, fun y _ => comm z y⟩,
    Subgroup.mem_center_iff.mpr fun y => (comm _ y).symm.eq⟩

private theorem exists_lift (hc : FullComparisonStatement.{u}) (hε : ε.val.val = epsilonMatrix m)
    (hne : ε ∉ special m d)
    (he : (fullFrame m d r hr).read ε = componentMatrix K .even (swapLast (m+1)))
    (hg : GeometryStatement.{u,v}) (s t : StandardFlag m d) (a : Signed (m+1))
    (ha : (level s r).Relative (level t r) a) :
    ∃ g : fullPoints m d, (fullFrame m d r hr).read g = matrix .even K a ∧
      (∀ h ∈ special m d, h ∈ fullM s ↔ g * h * g⁻¹ ∈ fullM t) ∧
      (g ∈ special m d ↔ ¬ outside .even a) := by
  have evenLift (q : StandardFlag m d) (b : Signed (m+1)) (hb : (level q r).Relative (level t r) b)
      (hp : Even b.flips.card) : ∃ g : fullPoints m d,
      (fullFrame m d r hr).read g = matrix .even K b ∧ g ∈ special m d ∧
      ∀ h ∈ special m d, h ∈ fullM q ↔ g * h * g⁻¹ ∈ fullM t := by
    obtain ⟨y,hy,_,_,ht⟩ := (hg F m d K r hr q).2.2 t b (fun _ _ => hp) hb
    have hcar := ht.mpr ⟨hb,rfl,by simp [level]⟩
    refine ⟨incl y,hy,incl_mem _,?_⟩
    intro h hh
    obtain ⟨x,rfl⟩ := special_range F hh
    rw [← map_inv, ← map_mul, ← map_mul, (components F hc hε q).1, (components F hc hε t).1]
    exact hcar x
  by_cases ho : outside .even a
  · have hb : (level s.flip r).Relative (level t r) (connectedPart .even a) := by
      rw [connectedPart, ite_eq_left ho]
      exact (flip_relative hr s).comp ha
    obtain ⟨y,hy,hys,hcar⟩ := evenLift s.flip _ hb
      (Nat.even_iff.mpr ((Pinning.good_connected a (valid a)).2 rfl))
    refine ⟨y * ε,?_,?_,?_⟩
    · rw [(faithful hr m).2.2, hy, he, Pinning.matrix_component a K]
      simp [componentMatrix, ho, swap_outside]
    · intro h hh
      obtain ⟨x,rfl⟩ := special_range F hh
      rw [(components F hc hε s).1, (components F hc hε s).2.2,
        hcar _ ((conj_special ε _).mpr (incl_mem _))]
      simp only [mul_inv_rev, mul_assoc]
    · simp [ho, (special m d).mul_mem_cancel_left hys, hne]
  · have hp : Even a.flips.card := Nat.even_iff.mpr (by
      have h := mt (fun h => show outside .even a from ⟨rfl,h⟩) ho
      omega)
    obtain ⟨y,hy,hys,hcar⟩ := evenLift s a ha hp
    exact ⟨y,hy,hcar,iff_of_true hys ho⟩

private theorem extends_of_carries (hc : FullComparisonStatement.{u})
    (hε : ε.val.val = epsilonMatrix m) (hne : ε ∉ special m d)
    (hext : ∀ q : StandardFlag m d, q.wing = none ∨ q.cuts.last = m → ε ∈ fullM q)
    {g : fullPoints m d} (hcarr : ∀ h, h ∈ fullM s ↔ g * h * g⁻¹ ∈ fullM t) :
    (s.wing = none ∨ s.cuts.last = m) ↔ (t.wing = none ∨ t.cuts.last = m) := by
  have aux (q : StandardFlag m d) (h : fullPoints m d) (hh : h ∈ fullM q)
      (hn : h ∉ special m d) : q.wing = none ∨ q.cuts.last = m := by
    obtain ⟨x,_,e | ⟨he,_⟩⟩ := (components F hc hε q).2.1 h hh
    · exact (hn (e ▸ incl_mem _)).elim
    · exact he
  constructor
  · intro hs
    exact aux t _ ((hcarr _).mp (hext s hs)) (mt (conj_special g ε).mp hne)
  · intro ht
    apply aux s (g⁻¹ * ε * (g⁻¹)⁻¹) _ (mt (conj_special g⁻¹ ε).mp hne)
    rw [hcarr]
    simpa [mul_assoc] using hext t ht

private theorem carries_of_commute (hc : FullComparisonStatement.{u})
    (hε : ε.val.val = epsilonMatrix m)
    (hext : ∀ q : StandardFlag m d, q.wing = none ∨ q.cuts.last = m → ε ∈ fullM q)
    {g : fullPoints m d} (hcomm : s.wing = none ∨ s.cuts.last = m → g * ε = ε * g)
    (hconn : ∀ h ∈ special m d, h ∈ fullM s ↔ g * h * g⁻¹ ∈ fullM t)
    (he : (s.wing = none ∨ s.cuts.last = m) ↔ (t.wing = none ∨ t.cuts.last = m)) :
    ∀ h, h ∈ fullM s ↔ g * h * g⁻¹ ∈ fullM t := by
  have aux (q q' : StandardFlag m d) (y : fullPoints m d) (hy : q.wing = none ∨ q.cuts.last = m → y * ε = ε * y)
      (hc' : ∀ h ∈ special m d, h ∈ fullM q → y * h * y⁻¹ ∈ fullM q')
      (he' : (q.wing = none ∨ q.cuts.last = m) → q'.wing = none ∨ q'.cuts.last = m)
      (h) (hh : h ∈ fullM q) : y * h * y⁻¹ ∈ fullM q' := by
    obtain ⟨x,hx,e⟩ := (components F hc hε q).2.1 h hh
    have hem := hc' (incl x) (incl_mem _) (((components F hc hε q).1 x).mpr hx)
    rcases e with rfl | ⟨hs,rfl⟩
    · exact hem
    · rw [← mul_assoc, mul_assoc, ← (show Commute y ε from hy hs).inv_left.eq, ← mul_assoc]
      exact (fullM q').mul_mem hem (hext _ (he' hs))
  intro h
  refine ⟨aux s t g hcomm (fun x hx => (hconn x hx).mp) he.mp h, fun hh => ?_⟩
  have inv (x) (hx : x ∈ special m d) (ht : x ∈ fullM t) :
      g⁻¹ * x * (g⁻¹)⁻¹ ∈ fullM s := by
    rw [hconn _ ((conj_special g⁻¹ x).mpr hx)]
    simpa [mul_assoc] using ht
  simpa [mul_assoc] using aux t s g⁻¹
    (fun ht => (show Commute g ε from hcomm (he.mpr ht)).inv_left.eq) inv he.mpr _ hh

private theorem torus_injective : Function.Injective (fun x : Lattice (m+1) =>
    torus .even K x (Units.mk0 2 two_ne_zero)) := by
  intro x y h
  ext i
  have e := congrArg (fun M : Square .even (m+1) K => M (left .even i) (left .even i)) h
  apply zpow_right_injective₀ (a := (2 : ℚ)) (by norm_num) (by norm_num)
  apply Rat.cast_injective (α := K)
  simpa only [torus, Matrix.diagonal_apply_eq, exponent_left, Units.val_mk0,
    Rat.cast_zpow, Rat.cast_ofNat] using e

/-- The two ways of changing the last sign agree on the target level when the two
representatives differ on the left by a connected Levi element after removing ε. -/
private theorem compare_actions {G : Type u} [Group G] {A : Frame .even (m+1) K G}
    (hf : A.Faithful) {g e y : G} {a : Signed (m+1)}
    (hg : A.read g = matrix .even K a) (he : A.read e = matrix .even K (swapLast (m+1)))
    (hy : g * e = e * y * g) (x : Lattice (m+1))
    (hc : Commute (A.read y) (torus .even K x (Units.mk0 2 two_ne_zero))) :
    a.act ((swapLast (m+1)).act (a.inverse.act x)) = (swapLast (m+1)).act x := by
  let T := fun z : Lattice (m+1) => torus .even K z (Units.mk0 2 two_ne_zero)
  let w := swapLast (m+1)
  have gT (z) : A.read g * T z = T (a.act z) * A.read g := by
    rw [hg]; exact matrix_mul_torus (valid _) _ _
  have eT (z) : A.read e * T z = T (w.act z) * A.read e := by
    rw [he]; exact matrix_mul_torus (valid _) _ _
  have yT : A.read y * T x = T x * A.read y := hc.eq
  let v := a.inverse.act x
  have hv : a.act v = x := a.act_inverse_act x
  have h : T (a.act (w.act v)) * A.read (g * e) = T (w.act x) * A.read (g * e) := by
    calc
      _ = A.read (g * e) * T v := by
        rw [hf.2.2, mul_assoc (A.read g), eT, ← mul_assoc (A.read g), gT, mul_assoc]
      _ = T (w.act x) * A.read (g * e) := by
        rw [hy, hf.2.2, hf.2.2, mul_assoc _ (A.read g), gT, hv,
          ← mul_assoc _ (T x), mul_assoc (A.read e) (A.read y) (T x), yT,
          ← mul_assoc (A.read e) (T x), eT]
        simp only [mul_assoc]
  have h' := congrArg (· * A.read (g * e)⁻¹) h
  simp only [mul_assoc, ← hf.2.2, mul_inv_cancel, hf.2.1, mul_one] at h'
  exact torus_injective (K := K) h'

private theorem fixes_of_carries {g : fullPoints m d} {a : Signed (m+1)}
    (ha : (level s r).Relative (level t r) a)
    (hg : (fullFrame m d r hr).read g = matrix .even K a)
    (he : (fullFrame m d r hr).read ε = matrix .even K (swapLast (m+1)))
    (ht : E.M = fullM t)
    (h : (fullFrame m d r hr).Realizes (fullLevel t r) E F.Carrier)
    (hsε : ε ∈ fullM s) (htε : ε ∈ fullM t)
    (hcarr : ∀ h, h ∈ fullM s ↔ g * h * g⁻¹ ∈ fullM t) :
    ∀ i, i.val + 1 = m + 1 → a.perm i = i := by
  let y := ε⁻¹ * (g * ε * g⁻¹)
  have hy : y ∈ E.M := ht.symm ▸ (fullM t).mul_mem ((fullM t).inv_mem htε) ((hcarr _).mp hsε)
  have hyS : y ∈ special m d := by
    refine ⟨y.property, ?_⟩
    change GeneralLinear.determinant (ε.val⁻¹ * (g.val * ε.val * g.val⁻¹)) = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (GeneralLinear.determinant g.val),
      mul_inv_cancel_right, inv_mul_cancel]
  have hy' : g * ε = ε * y * g := by simp [y, mul_assoc]
  let x : (fullLevel t r).splitCenter := ⟨(level t r).level, h.2.1.2.2,
    fun _ hq => (Finset.mem_filter.mp hq).2⟩
  let z : F.Carrierˣ := Units.mk0 2 two_ne_zero
  have hx := Frame.represents_eval h x
  have heq : Units.map (algebraMap F.Carrier K).toMonoidHom z = Units.mk0 2 two_ne_zero := by
    ext; simp [z, map_ofNat]
  apply last_fixed ha
  apply compare_actions h.1 hg he hy'
  have hread := hx.1 z
  rw [heq] at hread
  change Commute _ (torus .even K x.val (Units.mk0 2 two_ne_zero))
  rw [← hread]
  have hc := ((hx.2.1 z).2 ⟨y,hy⟩ hyS).symm.eq
  have h' := congrArg (fun a : E.M => (fullFrame m d r hr).read a.val) hc
  simp only [Subgroup.coe_mul, h.1.2.2] at h'
  exact h'

end FullGeometry
open FullGeometry

/-- Pass from the connected geometry and the two rational model comparisons
 to the full orthogonal geometry. -/
theorem fullGeometry_of_connected (hg : GeometryStatement.{u,v})
    (hc : FullComparisonStatement.{u}) (he : EpsilonStatement.{u,v}) :
    FullGeometryStatement.{u,v} := by
  intro p _ F m d K _ _ _ r hr s D hs
  obtain ⟨ε,hε,hne,_,hext,hread⟩ := he F m d
  obtain ⟨he₁,he₂⟩ := hread K r hr
  refine ⟨realizes F hr hc hε he₂ hs (hg F m d K r hr s).1,
    exhausts F hr hc hε hs (hg F m d K r hr s).2.1, ?_⟩
  intro t E ht a _ ha
  obtain ⟨g,hg',hconn,hpar⟩ := exists_lift F hr hc hε hne he₁ hg s t a ha
  refine ⟨g,hg',?_,hpar,?_⟩
  · intro h
    change h ∈ D.M ⊓ special m d ↔ g * h * g⁻¹ ∈ E.M ⊓ special m d
    rw [hs, ht, Subgroup.mem_inf, Subgroup.mem_inf, conj_special]
    exact and_congr_left (hconn h)
  · unfold Frame.Carries
    rw [hs, ht]
    constructor
    · intro hcar
      have hst := extends_of_carries F hc hε hne hext hcar
      refine ⟨ha, Bool.eq_iff_iff.mpr (by rw [ext_iff,ext_iff]; exact hst), ?_⟩
      intro hs'
      have hsε := (ext_iff F s r).mp hs'
      exact fixes_of_carries F hr ha hg' he₂ ht
        (realizes F hr hc hε he₂ ht (hg F m d K r hr t).1)
        (hext s hsε) (hext t (hst.mp hsε)) hcar
    · rintro ⟨_,heq,hfix⟩
      apply carries_of_commute F hc hε hext _ hconn
      · rw [← ext_iff F s r, ← ext_iff F t r, heq]
      · intro h
        have hf := faithful hr m
        apply hf.1
        rw [hf.2.2, hf.2.2, hg', he₂]
        exact commute_swap a (hfix ((ext_iff F s r).mpr h))

/-- The full orthogonal frame realizes and exhausts the split central cocharacters.
Relative signed permutations of either parity have pinned lifts carrying the connected
Levis, and these lifts carry the full Levis exactly under `Levi.FullRelative`. -/
theorem fullGeometry : FullGeometryStatement.{u,v} :=
  fullGeometry_of_connected geometry fullComparison epsilon

end Langlands.Endoscopy.ClassicalTits.Even
