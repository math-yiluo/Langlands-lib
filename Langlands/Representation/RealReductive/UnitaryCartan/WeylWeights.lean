import Langlands.Representation.RealReductive.UnitaryCartan.WeylClasses
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.GroupAction.Quotient

/-! # Weyl weights of unitary conjugacy classes -/

noncomputable section

namespace Langlands.RealReductive

variable {ι : Type*} {n : ℕ}

local notation "W" => UnitaryWeylGroup ι n

/-- The subgroup of Weyl permutations fixing the circle coordinates of a torus point. -/
def unitaryComplexStabilizer (θ : TorusAngles ι n) : Subgroup W where
  carrier := {w | ∀ i k, circlePoint (θ (i, w i k)) = circlePoint (θ (i, k))}
  one_mem' := fun _ _ => rfl
  mul_mem' {w v} hw hv := fun i k => (hw i (v i k)).trans (hv i k)
  inv_mem' {w} hw := fun i k => by
    change circlePoint (θ (i, (w i)⁻¹ k)) = circlePoint (θ (i, k))
    simpa using (hw i ((w i)⁻¹ k)).symm

private theorem mem_unitaryComplexStabilizer_conj (θ : TorusAngles ι n) (w b : W) :
    w * b * w⁻¹ ∈ unitaryComplexStabilizer θ ↔
      b ∈ unitaryComplexStabilizer (permuteUnitaryAngles w θ) := by
  constructor
  · intro h i k
    simpa [permuteUnitaryAngles] using h i (w i k)
  · intro h i k
    simpa [permuteUnitaryAngles] using h i ((w i)⁻¹ k)

variable [Fintype ι] [DecidableEq ι] (p : ι → ℕ)

theorem complexStabilizer_card_eq (θ : TorusAngles ι n) :
    (complexStabilizer ι n θ).card = Nat.card ↥(unitaryComplexStabilizer θ) := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype _ (fun w => by
    simp only [complexStabilizer, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl)).symm

theorem realStabilizer_card_eq (θ : TorusAngles ι n) :
    (realStabilizer ι n p θ).card =
      Nat.card ↥(unitaryComplexStabilizer θ ⊓ signatureWeylSubgroup (n := n) p) := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype _ (fun w => by
    simp only [realStabilizer, complexStabilizer, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl)).symm

theorem complexStabilizer_card_pos (θ : TorusAngles ι n) : 0 < (complexStabilizer ι n θ).card := by
  exact Finset.card_pos.mpr ⟨1, by simp [complexStabilizer]⟩

theorem complexStabilizer_eq_singleton_of_regular {θ : TorusAngles ι n}
    (hθ : vandermonde ι n θ ≠ 0) : complexStabilizer ι n θ = {1} := by
  classical
  have hinj := (unitaryVandermonde_ne_zero_iff θ).mp hθ
  ext w
  simp only [complexStabilizer, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h
    funext i
    exact Equiv.ext fun k => hinj i (h i k)
  · rintro rfl
    exact fun _ _ => rfl

theorem weylRatio_of_regular {θ : TorusAngles ι n} (hθ : vandermonde ι n θ ≠ 0) :
    weylRatio ι n p θ = 1 := by
  classical
  have hc := complexStabilizer_eq_singleton_of_regular hθ
  have hr : realStabilizer ι n p θ = {1} := by
    rw [realStabilizer, hc, Finset.filter_eq_self]
    intro w hw
    obtain rfl := Finset.mem_singleton.mp hw
    exact fun _ _ => Iff.rfl
  simp [weylRatio, hr, hc]

omit [Fintype ι] [DecidableEq ι] in
private theorem torusPoint_permute_eq_iff (θ : TorusAngles ι n) (v w : W) :
    torusPoint ι n p (permuteUnitaryAngles v θ) = torusPoint ι n p (permuteUnitaryAngles w θ) ↔
      v * w⁻¹ ∈ unitaryComplexStabilizer θ := by
  rw [torusPoint_eq_iff]
  constructor
  · intro h i k
    simpa [permuteUnitaryAngles] using h i ((w i)⁻¹ k)
  · intro h i k
    simpa [permuteUnitaryAngles] using h i (w i k)

theorem complexStabilizer_card_permute (θ : TorusAngles ι n) (w : W) :
    (complexStabilizer ι n (permuteUnitaryAngles w θ)).card = (complexStabilizer ι n θ).card := by
  rw [complexStabilizer_card_eq, complexStabilizer_card_eq]
  let e : W ≃ W := (Equiv.mulLeft w).trans (Equiv.mulRight w⁻¹)
  exact Nat.card_congr (e.subtypeEquiv fun b => (mem_unitaryComplexStabilizer_conj θ w b).symm)

omit [Fintype ι] [DecidableEq ι] in
/-- The Weyl permutations producing one real conjugacy class form a double coset. -/
theorem isConj_permuteUnitaryAngles_iff_mem_doubleCoset (θ : TorusAngles ι n) (w v : W) :
    IsConj (torusPoint ι n p (permuteUnitaryAngles w θ)) (torusPoint ι n p (permuteUnitaryAngles v θ)) ↔
      v ∈ DoubleCoset.doubleCoset w (unitaryComplexStabilizer θ) (signatureWeylSubgroup (n := n) p) := by
  rw [isConj_torusPoint_iff, DoubleCoset.mem_doubleCoset]
  simp only [permuteUnitaryAngles_mul]
  constructor
  · rintro ⟨b, hb, h⟩
    have ha := (torusPoint_permute_eq_iff p θ v (w * b)).mp h.symm
    exact ⟨v * (w * b)⁻¹, ha, b, hb, by simp [mul_assoc]⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨b, hb, ((torusPoint_permute_eq_iff p θ (a * w * b) (w * b)).mpr ?_).symm⟩
    simpa [mul_assoc] using ha

private abbrev leftRightMulAction {G : Type*} [Group G] (C B : Subgroup G) : MulAction (C × B) G where
  smul g x := (g.1 : G) * x * (g.2 : G)⁻¹
  one_smul x := by
    change (1 : G) * x * (1 : G)⁻¹ = x
    simp
  mul_smul g h x := by
    change ((g.1 : G) * (h.1 : G)) * x * ((g.2 : G) * (h.2 : G))⁻¹ =
      (g.1 : G) * ((h.1 : G) * x * (h.2 : G)⁻¹) * (g.2 : G)⁻¹
    simp [mul_assoc]

/-- The double-coset cardinal times the real stabilizer cardinal is the product of the
complex stabilizer cardinal and the signature Weyl group cardinal. -/
theorem card_unitaryWeylClass_mul_realStabilizer (θ : TorusAngles ι n) (w : W) :
    Nat.card {v : W // IsConj (torusPoint ι n p (permuteUnitaryAngles w θ))
      (torusPoint ι n p (permuteUnitaryAngles v θ))} *
        (realStabilizer ι n p (permuteUnitaryAngles w θ)).card =
      (complexStabilizer ι n θ).card * Nat.card ↥(signatureWeylSubgroup (n := n) p) := by
  classical
  let C := unitaryComplexStabilizer θ
  let B := signatureWeylSubgroup (n := n) p
  let S := unitaryComplexStabilizer (permuteUnitaryAngles w θ) ⊓ B
  let _ : MulAction (C × B) W := leftRightMulAction C B
  have horbit :
      MulAction.orbit (C × B) w = {v | IsConj (torusPoint ι n p (permuteUnitaryAngles w θ))
        (torusPoint ι n p (permuteUnitaryAngles v θ))} := by
    ext v
    rw [Set.mem_ofPred_eq, isConj_permuteUnitaryAngles_iff_mem_doubleCoset, DoubleCoset.mem_doubleCoset]
    constructor
    · rintro ⟨⟨a, b⟩, h⟩
      exact ⟨a.val, a.property, (b⁻¹).val, (b⁻¹).property, h.symm⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      refine ⟨(⟨a, ha⟩, ⟨b⁻¹, B.inv_mem hb⟩), ?_⟩
      change a * w * (b⁻¹)⁻¹ = a * w * b
      rw [inv_inv]
  have hstab (g : C × B) : g ∈ MulAction.stabilizer (C × B) w ↔
      (g.1 : W) = w * (g.2 : W) * w⁻¹ := by
    change (g.1 : W) * w * (g.2 : W)⁻¹ = w ↔ _
    rw [mul_inv_eq_iff_eq_mul, eq_comm (a := (g.1 : W)), mul_inv_eq_iff_eq_mul, eq_comm]
  let E : MulAction.stabilizer (C × B) w ≃ S :=
    { toFun := fun g => ⟨g.val.2.val, (mem_unitaryComplexStabilizer_conj θ w g.val.2.val).mp
          ((hstab g.val).mp g.property ▸ g.val.1.property), g.val.2.property⟩
      invFun := fun b =>
        ⟨(⟨w * b.val * w⁻¹,
            (mem_unitaryComplexStabilizer_conj θ w b.val).mpr b.property.1⟩,
          ⟨b.val, b.property.2⟩), (hstab _).mpr rfl⟩
      left_inv := fun g => Subtype.ext (Prod.ext (Subtype.ext ((hstab _).mp g.property).symm) rfl)
      right_inv := fun _ => rfl }
  have hcard := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (C × B) w)
  rw [Nat.card_prod, Nat.card_prod, horbit, Nat.card_congr E] at hcard
  rw [realStabilizer_card_eq, complexStabilizer_card_eq]
  exact hcard

private def unitaryWeylClass (θ : TorusAngles ι n) (w : W) : Finset W := by
  classical
  exact Finset.univ.filter fun v => IsConj (torusPoint ι n p (permuteUnitaryAngles w θ))
    (torusPoint ι n p (permuteUnitaryAngles v θ))

private theorem mem_unitaryWeylClass (θ : TorusAngles ι n) (w v : W) :
    v ∈ unitaryWeylClass p θ w ↔ IsConj (torusPoint ι n p (permuteUnitaryAngles w θ))
      (torusPoint ι n p (permuteUnitaryAngles v θ)) := by
  simp [unitaryWeylClass]

private theorem card_unitaryWeylClass (θ : TorusAngles ι n) (w : W) :
    (unitaryWeylClass p θ w).card * (realStabilizer ι n p (permuteUnitaryAngles w θ)).card =
      (complexStabilizer ι n θ).card * Nat.card ↥(signatureWeylSubgroup (n := n) p) := by
  classical
  have h := card_unitaryWeylClass_mul_realStabilizer p θ w
  rwa [Nat.card_eq_fintype_card, Fintype.card_of_subtype _ (mem_unitaryWeylClass p θ w)] at h

private theorem sum_weylRatio_unitaryWeylClass (θ : TorusAngles ι n) (w : W) :
    ∑ v ∈ unitaryWeylClass p θ w, (weylRatio ι n p (permuteUnitaryAngles v θ) : ℂ) =
      (Nat.card ↥(signatureWeylSubgroup (n := n) p) : ℂ) := by
  have he (v : W) (hv : v ∈ unitaryWeylClass p θ w) :
      (weylRatio ι n p (permuteUnitaryAngles v θ) : ℂ) =
        (weylRatio ι n p (permuteUnitaryAngles w θ) : ℂ) := by
    rw [mem_unitaryWeylClass] at hv
    have hclass : unitaryWeylClass p θ v = unitaryWeylClass p θ w := by
      ext u
      simp only [mem_unitaryWeylClass]
      exact ⟨hv.trans, hv.symm.trans⟩
    have hpos : 0 < (unitaryWeylClass p θ w).card :=
      Finset.card_pos.mpr ⟨v, (mem_unitaryWeylClass p θ w v).mpr hv⟩
    have hc := (card_unitaryWeylClass p θ v).trans (card_unitaryWeylClass p θ w).symm
    rw [hclass] at hc
    simp only [weylRatio, complexStabilizer_card_permute, Nat.eq_of_mul_eq_mul_left hpos hc]
  rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul, weylRatio, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_natCast, complexStabilizer_card_permute,
    ← mul_div_assoc, ← Nat.cast_mul, card_unitaryWeylClass, Nat.cast_mul]
  have hne : ((complexStabilizer ι n θ).card : ℂ) ≠ 0 := by
    exact_mod_cast (complexStabilizer_card_pos θ).ne'
  field_simp

/-- Sum a Weyl-indexed family with the stabilizer ratio as its weight. Each real class
contributes its common value times the cardinal of the signature Weyl group. -/
theorem sum_unitaryWeyl_weighted {J : Type*} [Fintype J] (θ : TorusAngles ι n)
    (q : J → productUnitaryGroup ι n p)
    (hdistinct : Pairwise fun j k => ¬ IsConj (q j) (q k))
    (hrep : ∀ j, ∃ w : W, IsConj (torusPoint ι n p (permuteUnitaryAngles w θ)) (q j))
    (hcover : ∀ w : W, ∃ j, IsConj (q j) (torusPoint ι n p (permuteUnitaryAngles w θ)))
    (F : W → ℂ) (A : J → ℂ)
    (hF : ∀ w j, IsConj (q j) (torusPoint ι n p (permuteUnitaryAngles w θ)) →
      F w = (weylRatio ι n p (permuteUnitaryAngles w θ) : ℂ) * A j) :
    (∑ w, F w) = (Nat.card ↥(signatureWeylSubgroup (n := n) p) : ℂ) * ∑ j, A j := by
  classical
  choose pick hpick using hcover
  choose rep hrep' using hrep
  have hfiber (j : J) : Finset.univ.filter (fun w => pick w = j) = unitaryWeylClass p θ (rep j) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_unitaryWeylClass]
    constructor
    · intro he
      exact (hrep' j).trans (he ▸ hpick w)
    · intro h
      by_contra hne
      exact hdistinct hne ((hpick w).trans (h.symm.trans (hrep' j)))
  rw [← Finset.sum_fiberwise (Finset.univ : Finset W) pick F, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc
    _ = ∑ w ∈ Finset.univ.filter (fun w => pick w = j),
        (weylRatio ι n p (permuteUnitaryAngles w θ) : ℂ) * A j := by
      refine Finset.sum_congr rfl fun w hw => hF w j ?_
      exact (Finset.mem_filter.mp hw).2 ▸ hpick w
    _ = _ := by rw [hfiber, ← Finset.sum_mul, sum_weylRatio_unitaryWeylClass]

omit [DecidableEq ι] in
/-- Permuting within signature blocks preserves the number of noncompact collisions. -/
theorem noncompactCollisionCount_permute (θ : TorusAngles ι n) (w : W)
    (hw : w ∈ signatureWeylSubgroup (n := n) p) :
    noncompactCollisionCount ι n p (permuteUnitaryAngles w θ) =
      noncompactCollisionCount ι n p θ := by
  let e : (ι × Fin n × Fin n) ≃ (ι × Fin n × Fin n) :=
    { toFun := fun r => (r.1, w r.1 r.2.1, w r.1 r.2.2)
      invFun := fun r => (r.1, (w r.1)⁻¹ r.2.1, (w r.1)⁻¹ r.2.2)
      left_inv := fun r => by simp
      right_inv := fun r => by simp }
  unfold noncompactCollisionCount
  refine Finset.card_equiv e fun r => ?_
  simp only [e, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and,
    permuteUnitaryAngles, ← not_lt, hw r.1 r.2.1, hw r.1 r.2.2]

omit [DecidableEq ι] in
/-- Real-conjugate torus points have the same number of noncompact collisions. -/
theorem noncompactCollisionCount_eq_of_isConj {θ ψ : TorusAngles ι n}
    (h : IsConj (torusPoint ι n p θ) (torusPoint ι n p ψ)) :
    noncompactCollisionCount ι n p θ = noncompactCollisionCount ι n p ψ := by
  obtain ⟨w, hw, he⟩ := (isConj_torusPoint_iff p θ ψ).mp h
  rw [← noncompactCollisionCount_permute p θ w hw]
  have hcoord := (torusPoint_eq_iff p _ _).mp he
  unfold noncompactCollisionCount
  simp_rw [hcoord]

end Langlands.RealReductive
