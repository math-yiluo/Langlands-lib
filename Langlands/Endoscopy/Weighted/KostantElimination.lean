import Langlands.Endoscopy.Weighted.KostantRootAction
import Langlands.Ngo.PrincipalBorelProof
import Langlands.GroupScheme.Rational.RelativeTitsNondegeneracy

/-! # Height elimination in the two unipotent subgroups -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Ngo
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

namespace Langlands.Endoscopy.Weighted.KostantElimination

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom]

local notation "L" => Additive (lieKernel G k)
local notation "Points" => Lie.AffinePoints G k

section Correction

/-- A group element subtracts `e` modulo `W` from every perturbation of `X` in `V`,
keeping the perturbation in `V`. -/
private def Corrects (U : Subgroup Points) (X : L) (V W : Submodule k L) (e : L) : Prop :=
  ∃ g : Lie.AffinePoints G k, g ∈ U ∧
    ∀ y : L, y ∈ V → ∃ z : L, z ∈ V ∧ adjoint G k g (X + y) = X + z ∧ z - y + e ∈ W

private theorem correct_of_mem (U : Subgroup Points) (X : L) (V W : Submodule k L)
    {e : L} (he : e ∈ W) : Corrects U X V W e := by
  refine ⟨1, U.one_mem, fun y hy => ⟨y, hy, ?_, ?_⟩⟩
  · rw [map_one]
    rfl
  · simpa only [sub_self, zero_add] using he

private theorem Corrects.add {U : Subgroup Points} {X : L} {V W : Submodule k L}
    {a b : L} (ha : Corrects U X V W a)
    (hb : Corrects U X V W b) : Corrects U X V W (a + b) := by
  obtain ⟨g, hg, hga⟩ := ha
  obtain ⟨h, hh, hhb⟩ := hb
  refine ⟨h * g, U.mul_mem hh hg, fun y hy => ?_⟩
  obtain ⟨z, hz, hgz, ha⟩ := hga y hy
  obtain ⟨w, hw, hhw, hb⟩ := hhb z hz
  refine ⟨w, hw, ?_, ?_⟩
  · rw [map_mul, Module.End.mul_apply, hgz, hhw]
  · rw [show w - y + (a + b) = (z - y + a) + (w - z + b) by abel]
    exact W.add_mem ha hb

private theorem correct_of_action {U : Subgroup Points} {X : L} {V W : Submodule k L}
    (hW : W ≤ V) {e : L} (he : e ∈ V) {g : Points}
    (hg : g ∈ U) (hX : adjoint G k g X - X + e ∈ W)
    (hy : ∀ y ∈ V, adjoint G k g y - y ∈ W) : Corrects U X V W e := by
  refine ⟨g, hg, fun y h => ?_⟩
  let z := adjoint G k g (X + y) - X
  have hz : z - y + e ∈ W := by
    rw [show z - y + e = (adjoint G k g X - X + e) + (adjoint G k g y - y) by
      unfold z; rw [map_add]; abel]
    exact W.add_mem hX (hy y h)
  refine ⟨z, ?_, by unfold z; abel, hz⟩
  simpa only [add_sub_cancel_right, sub_add_cancel] using V.add_mem (V.sub_mem (hW hz) he) h

end Correction

variable (p : SplitPinning G)

/-- The strict filtration for the grading oriented by `s = 1` or `s = -1`. -/
private def higher (s d : ℤ) : Submodule k L :=
  ⨆ i : {i : ℤ // d < i}, principalGrade p (s * i.val)

private theorem grade_le (s : ℤ) {d i : ℤ} (hi : d < i) :
    principalGrade p (s * i) ≤ higher p s d :=
  le_iSup (fun j : {j : ℤ // d < j} => principalGrade p (s * j.val)) ⟨i, hi⟩

private theorem higher_anti (s : ℤ) {d d' : ℤ} (h : d ≤ d') :
    higher p s d' ≤ higher p s d :=
  iSup_le fun i => grade_le p s (lt_of_le_of_lt h i.2)

private theorem higher_succ (s d : ℤ) :
    higher p s d ≤ principalGrade p (s * (d + 1)) ⊔ higher p s (d + 1) := by
  refine iSup_le fun i => ?_
  rcases (show i.val = d + 1 ∨ d + 1 < i.val from by have := i.2; omega) with h | h
  · rw [h]; exact le_sup_left
  · exact (grade_le p s h).trans le_sup_right

/-- Remove one degree at a time, allowing a retained submodule `C` at every step. -/
private theorem eliminate (s d : ℤ) (hs : s = 1 ∨ s = -1) (U : Subgroup Points)
    (X : L) (C : Submodule k L)
    (hstep : ∀ n : ℤ, 0 < n → ∀ e ∈ principalGrade p (s * (d + n)),
      Corrects U X (higher p s d) (higher p s (d + n) ⊔ C) e)
    (start target : L) (ha : start ∈ higher p s d) (hb : target ∈ higher p s d) :
    ∃ g ∈ U, ∃ c ∈ C, adjoint G k g (X + start) = X + (target + c) := by
  have iterate (m : ℕ) : ∃ g ∈ U, ∃ y ∈ higher p s d,
      adjoint G k g (X + start) = X + y ∧ y - target ∈ higher p s (d + m) ⊔ C := by
    induction m with
    | zero =>
      refine ⟨1, U.one_mem, start, ha, ?_, ?_⟩
      · rw [map_one]; rfl
      · rw [Nat.cast_zero, add_zero]
        exact Submodule.mem_sup_left (sub_mem ha hb)
    | succ m ih =>
      obtain ⟨g, hg, y, hy, heq, herr⟩ := ih
      have hle := sup_le_sup (higher_succ p s (d + m)) (le_refl C)
      rw [sup_assoc, add_assoc] at hle
      obtain ⟨e, he, w, hw, hew⟩ := Submodule.mem_sup.mp (hle herr)
      obtain ⟨u, hu, hu'⟩ := hstep (m + 1) (by omega) e he
      obtain ⟨z, hz, huz, hres⟩ := hu' y hy
      refine ⟨u * g, U.mul_mem hu hg, z, hz, ?_, ?_⟩
      · rw [map_mul, Module.End.mul_apply, heq, huz]
      · rw [Nat.cast_succ, show z - target = z - y + e + w by rw [add_assoc, hew]; abel]
        exact add_mem hres hw
  let m := coxeterBound p.base + d.natAbs
  have hempty : higher p s (d + m) = ⊥ := by
    apply bot_unique
    refine iSup_le fun i => (principalGrade_eq_bot_of_lt_natAbs p _ ?_).le
    have hi := i.2
    unfold m at hi
    rcases hs with rfl | rfl <;> simp only [one_mul, neg_mul] <;> omega
  obtain ⟨g, hg, y, _, heq, hy⟩ := iterate m
  rw [hempty, bot_sup_eq] at hy
  exact ⟨g, hg, y - target, hy, by rw [heq]; abel⟩

local notation "Char" => characterLattice p.torus

private def ht : Char →ₗ[ℤ] ℤ :=
  (latticePairing p.torus).flip p.positiveCocharacter

private theorem grade_eq (i : ℤ) :
    principalGrade p i =
      ⨆ β : {β : Char // ht p β = p.positiveScale * i}, weightSpace p.inclusion β.val := by
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  rw [principalGrade_eq_weightSpace_positiveGm, SplitPinning.positiveGm,
    weightSpace_cocharacter_eq_iSup p.isSplitTorus, iSup_subtype']
  rfl

/-- A weight shift by at least `r` times a root in degree `s * n` raises
the oriented degree by at least `r * n`. -/
private theorem shift (s : ℤ) {n : ℤ} (hn : 0 < n) {α : Char}
    (ha : ht p α = p.positiveScale * (s * n)) (r : ℕ)
    (D : Module.End k L)
    (hD : ∀ (β : Char) (v : L), v ∈ weightSpace p.inclusion β →
      D v ∈ ⨆ m : ℕ, weightSpace p.inclusion (β + (m + r) • α))
    {i b : ℤ} (hb : b < i + r * n) :
    principalGrade p (s * i) ≤ (higher p s b).comap D := by
  rw [grade_eq]
  refine iSup_le fun β v hv => ?_
  apply (show (⨆ m : ℕ, weightSpace p.inclusion (β.val + (m + r) • α)) ≤
    higher p s b from ?_) (hD β.val v hv)
  refine iSup_le fun m => ?_
  have h : b < i + ((m + r : ℕ) : ℤ) * n := by
    rw [Nat.cast_add, add_mul]
    have := mul_nonneg (Int.natCast_nonneg m) hn.le
    omega
  refine le_trans ?_ (grade_le p s h)
  rw [grade_eq]
  have hh : ht p (β.val + (m + r) • α) =
      p.positiveScale * (s * (i + ((m + r : ℕ) : ℤ) * n)) := by
    rw [map_add, map_nsmul, nsmul_eq_mul, β.property, ha]
    ring
  exact le_iSup_of_le ⟨_, hh⟩ le_rfl

private theorem raise (s d : ℤ) {n : ℤ} (hn : 0 < n) {α : Char}
    (ha : ht p α = p.positiveScale * (s * n)) {g : Points}
    (hg : ∀ (β : Char) (v : L), v ∈ weightSpace p.inclusion β →
      adjoint G k g v - v ∈ ⨆ m : ℕ, weightSpace p.inclusion (β + (m + 1) • α))
    (y : L) (hy : y ∈ higher p s d) : adjoint G k g y - y ∈ higher p s (d + n) := by
  have h : higher p s d ≤ (higher p s (d + n)).comap (adjoint G k g - LinearMap.id) := by
    refine iSup_le fun i => shift p s hn ha 1 _ hg ?_
    rw [Nat.cast_one, one_mul]
    exact add_lt_add_left i.property n
  exact h hy

private theorem root_ht (a : p.rootIndex) {i : ℤ} (hi : p.base.height a = i) :
    ht p (p.rootDatum.root a) = p.positiveScale * i := by
  change latticePairing p.torus (p.rootDatum.root a) p.positiveCocharacter = _
  rw [p.latticePairing_root_positiveCocharacter, hi]

private theorem negative_step (z : RegularCartan p) (n : ℤ) (hn : 0 < n)
    (e : L) (he : e ∈ principalGrade p (-1 * (0 + n))) :
    Corrects (kostantUMinus p) z.vector (higher p (-1) 0) (higher p (-1) (0 + n) ⊔ ⊥) e := by
  rw [zero_add, sup_bot_eq]
  rw [zero_add, principalGrade, ite_eq_right (by omega), iSup_subtype'] at he
  refine Submodule.iSup_induction _ he
    (motive := Corrects (kostantUMinus p) z.vector (higher p (-1) 0) (higher p (-1) n))
    ?_ (correct_of_mem _ _ _ _ (Submodule.zero_mem _)) (fun _ _ => Corrects.add)
  rintro ⟨a, ha⟩ w hw
  have hr : p.rootDatum.root a ∈ roots p.inclusion := p.isRootDatum.2.1 ▸ Set.mem_range_self a
  have hreg : (Lie.characterValue (p.rootDatum.root a) z.ξ.val : DualNumber k).snd ≠ 0 := by
    rw [← z.tangent]
    exact z.regular a
  obtain ⟨g, hg, hH, hshift⟩ :=
    KostantRootAction.rootTranslation p z.ξ _ hr hreg (-w) (neg_mem hw)
  have hpos : 0 < latticePairing p.torus (p.rootDatum.root a) (-p.positiveCocharacter) := by
    rw [map_neg, p.latticePairing_root_positiveCocharacter, ha, neg_one_mul, mul_neg, neg_neg]
    exact mul_pos p.positiveScale_pos hn
  have hminus := RelativeRoot.subgroup_le_dynamicUnipotent p.inclusion
    (-p.positiveCocharacter) hpos _ hg
  rw [groupHom_neg_comp_eq_oppositeCocharacter] at hminus
  have hw' := rootWeightSpace_le_principalGrade p a hw
  rw [ha] at hw'
  refine correct_of_action (higher_anti p _ hn.le) (grade_le p _ hn hw')
    (show g ∈ kostantUMinus p from hminus) ?_ ?_
  · rw [RegularCartan.vector, hH, add_sub_cancel_right, neg_add_cancel]
    exact Submodule.zero_mem _
  · simpa only [zero_add] using raise p (-1) 0 hn (root_ht p a ha) hshift

/-- A negative unipotent point translates the regular toral vector by the lowering vector. -/
theorem negative (hc : GoodCharacteristic k p.base) (z : RegularCartan p) :
    ∃ v ∈ kostantUMinus p, adjoint G k v z.vector = z.vector + principalMinus p := by
  have hf : principalMinus p ∈ higher p (-1) 0 := by
    apply grade_le p _ (show (0 : ℤ) < 1 by decide)
    rw [mul_one]
    exact (principalGrading k G p hc).2.1
  obtain ⟨v, hv, c, hc', h⟩ := eliminate p (-1) 0 (Or.inr rfl) (kostantUMinus p)
    z.vector ⊥ (negative_step p z) 0 (principalMinus p) (Submodule.zero_mem _) hf
  rw [Submodule.mem_bot] at hc'
  exact ⟨v, hv, by simpa only [hc', add_zero] using h⟩

private theorem centralizer_le (hc : GoodCharacteristic k p.base) :
    principalCentralizer p ≤ higher p 1 (-1) := by
  rw [(principalBorelDecomposition k G p hc).2.2.2.1]
  refine iSup_le fun n => le_trans inf_le_left ?_
  simpa only [one_mul] using grade_le p 1 (show (-1 : ℤ) < n by omega)

private theorem positive_image (hc : GoodCharacteristic k p.base) (n : ℤ) (hn : 0 < n)
    (x : L) (hx : x ∈ principalGrade p n) :
    Corrects (kostantUPlus p) (principalMinus p) (higher p 1 (-1))
      (higher p 1 (-1 + n) ⊔ principalCentralizer p) (LieAlgebra.ad k _ (principalMinus p) x) := by
  let F := LieAlgebra.ad k _ (principalMinus p)
  let W := higher p 1 (-1 + n) ⊔ principalCentralizer p
  rw [principalGrade, ite_eq_right hn.ne', iSup_subtype'] at hx
  refine Submodule.iSup_induction _ hx (motive := fun y =>
    Corrects (kostantUPlus p) (principalMinus p) (higher p 1 (-1)) W (F y)) ?_ ?_ ?_
  · rintro ⟨a, ha⟩ w hw
    have hr : p.rootDatum.root a ∈ roots p.inclusion := p.isRootDatum.2.1 ▸ Set.mem_range_self a
    obtain ⟨g, hg, hfirst⟩ := KostantRootAction.firstOrder p _ hr w hw
    have hpos : 0 < latticePairing p.torus (p.rootDatum.root a) p.positiveCocharacter := by
      rw [p.latticePairing_root_positiveCocharacter, ha]
      exact mul_pos p.positiveScale_pos hn
    have hplus : g ∈ kostantUPlus p :=
      RelativeRoot.subgroup_le_dynamicUnipotent p.inclusion p.positiveCocharacter hpos _ hg
    have hht : ht p (p.rootDatum.root a) = p.positiveScale * (1 * n) := by
      rw [one_mul]
      exact root_ht p a ha
    have hf := (principalGrading k G p hc).2.1
    have hw' := rootWeightSpace_le_principalGrade p a hw
    rw [ha] at hw'
    have hFw : F w ∈ higher p 1 (-1) := by
      apply grade_le p 1 (show (-1 : ℤ) < -1 + n by omega)
      rw [one_mul]
      exact lie_mem_principalGrade p hf hw'
    refine correct_of_action (sup_le (higher_anti p 1 (by omega)) (centralizer_le p hc))
      hFw hplus (Submodule.mem_sup_left ?_) (fun y hy => Submodule.mem_sup_left ?_)
    · change adjoint G k g (principalMinus p) - principalMinus p + ⁅principalMinus p, w⁆ ∈ _
      rw [← lie_skew, ← sub_eq_add_neg]
      have h := shift p 1 hn hht 2 (adjoint G k g - LinearMap.id - LieAlgebra.ad k _ w)
        hfirst (i := -1) (b := -1 + n) (by norm_num; omega)
      rw [one_mul] at h
      exact h hf
    · exact raise p 1 (-1) hn hht (KostantRootAction.shifted_of_firstOrder p hw hfirst) y hy
  · rw [map_zero]
    exact correct_of_mem _ _ _ _ (Submodule.zero_mem _)
  · intro y z hy hz
    rw [map_add]
    exact hy.add hz

private theorem positive_step (hc : GoodCharacteristic k p.base) (n : ℤ) (hn : 0 < n)
    (e : L) (he : e ∈ principalGrade p (1 * (-1 + n))) :
    Corrects (kostantUPlus p) (principalMinus p) (higher p 1 (-1))
      (higher p 1 (-1 + n) ⊔ principalCentralizer p) e := by
  have hs := ((principalBorelDecomposition k G p hc).2.2.2.2.2.2 (-1 + n) (by omega)).1
  rw [show (-1 : ℤ) + n + 1 = n by omega] at hs
  rw [one_mul, ← hs] at he
  obtain ⟨a, ha, c, hc', rfl⟩ := Submodule.mem_sup.mp he
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp ha
  exact (positive_image p hc n hn x hx).add
    (correct_of_mem _ _ _ _ (Submodule.mem_sup_right hc'.2))

/-- Positive unipotent conjugation puts the perturbed lowering vector in the slice. -/
theorem positive (hc : GoodCharacteristic k p.base) (z : RegularCartan p) :
    ∃ u ∈ kostantUPlus p, ∃ c ∈ principalCentralizer p,
      adjoint G k u (z.vector + principalMinus p) = principalMinus p + c := by
  have hH : z.vector ∈ higher p 1 (-1) := by
    apply grade_le p 1 (show (-1 : ℤ) < 0 by decide)
    rw [mul_zero, principalGrade, ite_eq_left rfl]
    exact SubgroupFunctor.mem_range.mpr ⟨z.ξ.val, rfl⟩
  obtain ⟨u, hu, c, hc', h⟩ := eliminate p 1 (-1) (Or.inl rfl) (kostantUPlus p)
    (principalMinus p) (principalCentralizer p) (positive_step p hc) z.vector 0 hH
    (Submodule.zero_mem _)
  exact ⟨u, hu, c, hc', by simpa only [zero_add, add_comm (principalMinus p) z.vector] using h⟩

end Langlands.Endoscopy.Weighted.KostantElimination
