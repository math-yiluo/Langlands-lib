import Langlands.Stabilization.Descent.DescentReciprocal

/-! # Undoing the pair refinement for the reciprocal convention -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Global GeometricCoefficients StableParameters DescentMarking DescentRefinement
open DescentCorrection DescentComparison
open scoped Classical

universe u v w z s

namespace DescentReciprocal

private lemma inv_sq_smul_eq_self_iff {M : Type} [AddCommGroup M] [Module ℂ M] (n : ℕ) (x : M) :
    ((n : ℂ)^2)⁻¹ • x = x ↔ n = 1 ∨ x = 0 := by
  constructor
  · intro he
    by_cases hx : x = 0
    · exact Or.inr hx
    have hz : (((n : ℂ)^2)⁻¹ - 1) • x = 0 := by rw [sub_smul, he, one_smul, sub_self]
    have hh := inv_eq_one.mp (sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hx))
    rw [pow_two] at hh
    have hn : n * n = 1 := by exact_mod_cast hh
    exact Or.inl (Nat.eq_one_of_dvd_one ⟨n, hn.symm⟩)
  · rintro (rfl | rfl) <;> simp

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {E : Expansion.{u} F V} (L : E.Torus) (x : Stab E.C)

-- Use the reciprocal family for both proper and principal indices.
private abbrev childValue (E : Expansion F V) (j : E.Index) := value E.P E.R E.D (E.child j)

private def scaledTerm (E : Expansion F V) (x : Stab E.C) (j : E.Index) : E.Space :=
  E.weighted j (∑ᶠ y ∈ {y | E.norm j y = x}, childValue E j y)

private def scaledSummand (p : Pair E.C) (t : L.T) : E.Space :=
  let j := L.q t
  (Nat.card (E.outer j) : ℂ) • E.weighted j
    (marked (E.H (E.child j).val) (E.H E.i) (L.raw t) (childValue E j) p)

private def scaledRefined (p : Pair E.C) : E.Space :=
  (weight (E.H E.i) p)⁻¹ • ∑ t, scaledSummand L p t

private lemma supported (hs : E.Supported x) (j : E.Index) :
    ({y | E.norm j y = x} ∩ Function.support (childValue E j)).Finite := by
  apply (hs j).subset
  rintro y ⟨h, hne⟩
  refine ⟨h, fun hz => hne ?_⟩
  change E.values j y = 0 at hz
  change ((components E.P E.D (E.child j) y : ℂ)^2)⁻¹ • E.values j y = 0
  rw [hz, smul_zero]

private theorem expansion_eq_sum (E : Expansion F V) (x : Stab E.C) :
    expansion E.P E.R E.D E.i x = ∑ j, scaledTerm E x j := by
  rw [expansion, Fintype.sum_sum_type, Pi.add_apply]
  congr 1
  · by_cases h : (E.S.input E.i).X.QuasiSplitInner
    · let a : {_z : Unit // (E.S.input E.i).X.QuasiSplitInner} := ⟨(), h⟩
      rw [dite_eq_left h, Fintype.sum_subsingleton _ a]
      change value E.P E.R E.D ⟨E.i, h⟩ x =
        ∑ᶠ y ∈ ({x} : Set (Stab E.C)), value E.P E.R E.D ⟨E.i, h⟩ y
      rw [finsum_mem_singleton]
    · let : IsEmpty {_z : Unit // (E.S.input E.i).X.QuasiSplitInner} := ⟨fun z => h z.property⟩
      rw [dite_eq_right h, Fintype.sum_empty]
      rfl

private theorem forget_sum (count : ∀ j, Nat.card {t // L.q t = j} * Nat.card (E.B j).W *
    Nat.card (E.outer j) = Nat.card E.C.W) :
    (∑ t, ((Nat.card (E.outer (L.q t)) : ℂ) * Nat.card (E.B (L.q t)).W) •
      scaledTerm E x (L.q t)) =
      (Nat.card E.C.W : ℂ) • expansion E.P E.R E.D E.i x := by
  rw [expansion_eq_sum, Finset.smul_sum, ← Fintype.sum_fiberwise L.q]
  refine Finset.sum_congr rfl fun j _ => ?_
  trans ∑ _t : {t // L.q t = j},
    ((Nat.card (E.outer j) : ℂ) * Nat.card (E.B j).W) • scaledTerm E x j
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [t.property]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_comm (Nat.card (E.outer j) : ℂ),
    ← mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul, count]

private theorem finite_sum {α M : Type} [AddCommMonoid M] {s : Set α}
    (h : s.Finite) (a : α → M) :
    ∑ᶠ p ∈ s, a p = ∑ p ∈ h.toFinset, a p :=
  finsum_mem_eq_sum_of_subset _ (by rw [h.coe_toFinset]; exact Set.inter_subset_left)
    (by rw [h.coe_toFinset])

private theorem total (hp : ChamberParametersStatement) (hc : ChamberFibreStatement)
    (hm : DescentMarkingStatement.{0}) (hw : ∀ i, ContinuousWeyl (E.P.data i).source)
    (hs : E.Supported x) (hf : ((E.H E.i).fibre x).Finite) (t : L.T) :
    (∑ᶠ p ∈ (E.H E.i).fibre x, scaledSummand L p t) =
      ((Nat.card (E.outer (L.q t)) : ℂ) * Nat.card (E.B (L.q t)).W) • scaledTerm E x (L.q t) := by
  have h := ((hm hp hc (E.H (E.child (L.q t)).val) (E.H E.i) (hw _) (hw _)).2
    (L.raw t) (E.norm (L.q t)) (L.compatible t) x (childValue E (L.q t)) (supported x hs _)).2.2.2
  rw [finite_sum hf] at h ⊢
  simp only [scaledSummand, ← Finset.smul_sum, ← map_sum, h, map_smul, scaledTerm, mul_smul]

private lemma eligible (E : Expansion F V) (j : E.Index) (y : Stab (E.B j))
    (hy : childValue E j y ≠ 0) : E.eligible j y := by
  by_contra h
  apply hy
  unfold childValue value System.Parameters.descended System.Parameters.CentralizerData.auxiliary
  unfold Expansion.eligible at h
  rw [ite_eq_right h, smul_zero]

variable (p : Pair E.C) [∀ t, Fintype (L.admissible p t)]

private lemma split_summand (ho : ∀ t : L.Triple p, order L p t =
    components E.P E.D (E.child (L.q t.1)) t.2.val.classOf) (t : L.T) :
    scaledSummand L p t = ∑ q : L.admissible p t,
      ((order L p ⟨t, q⟩ : ℂ)^2)⁻¹ • L.contribution p ⟨t, q⟩ := by
  let j := L.q t
  let a := fun q : Pair (E.B j) =>
    weight (E.H (E.child j).val) q • childValue E j q.classOf
  have h : marked (E.H (E.child j).val) (E.H E.i) (L.raw t) (childValue E j) p =
      ∑ q : L.admissible p t, a q.val := by
    let s := (L.admissible p t).toFinset
    have hs (q) : q ∈ s ↔ q ∈ L.admissible p t := Set.mem_toFinset
    rw [← Finset.sum_subtype s hs a]
    apply finsum_mem_eq_sum_of_subset
    · rintro q ⟨hq, hne⟩
      refine (hs q).mpr ⟨hq, eligible E j _ ?_⟩
      intro he
      apply hne
      change weight (E.H (E.child j).val) q • childValue E j q.classOf = 0
      rw [he, smul_zero]
    · exact fun q hq => ((hs q).mp hq).1
  change (Nat.card (E.outer j) : ℂ) • E.weighted j
    (marked (E.H (E.child j).val) (E.H E.i) (L.raw t) (childValue E j) p) = _
  rw [h, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [ho]
  dsimp only [a, j, childValue, value, Expansion.Torus.contribution, Expansion.values]
  rw [smul_comm (weight _ _), map_smul, smul_comm (Nat.card _ : ℂ)]

private lemma scaledRefined_eq_sub_excess (B : Data L p)
    (h : L.refined p = ∑ k, L.partialSum p B.Y B.π k)
    (ho : ∀ t : L.Triple p, order L p t =
      components E.P E.D (E.child (L.q t.1)) t.2.val.classOf) :
    scaledRefined L p = L.refined p - excess L p := by
  have hs : L.refined p = (weight (E.H E.i) p)⁻¹ • ∑ t, L.contribution p t := by
    rw [h, ← Fintype.sum_fiberwise B.π, Finset.smul_sum]
    rfl
  rw [scaledRefined, hs, excess, finsum_eq_sum_of_fintype, ← smul_sub, ← Finset.sum_sub_distrib,
    Fintype.sum_sigma]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [split_summand L p ho]
  exact Finset.sum_congr rfl fun q _ => by rw [sub_smul, one_smul, sub_sub_cancel]

end DescentReciprocal

open DescentReciprocal

set_option maxHeartbeats 1600000 in
theorem descentReciprocal : DescentReciprocalStatement := by
  constructor
  · intro F _ _ V S P R D i y
    refine ⟨fun he hg => ?_, DescentReciprocal.inv_sq_smul_eq_self_iff _ _⟩
    rw [value, System.Parameters.descended, System.Parameters.CentralizerData.auxiliary,
      ite_eq_left ⟨he, hg⟩]
    let n := components P D i y
    have h : (D i y).evaluate (D i y).descent = (n : ℂ) • DescentXi.base (D i y) := by
      let a : ℂ := (D i y).model.ambient.tau
      let b : ℂ := ((D i y).model.central.tau : ℂ)⁻¹
      let T := (D i y).stableUnipotent.comp
        ((D i y).descent.comp (S.input i.val).stable.classOf)
      change ((n : ℂ) * a * b) • T = (n : ℂ) • ((a * b) • T)
      rw [smul_smul, mul_assoc]
    rw [h, smul_smul]
    change (((n : ℂ)^2)⁻¹ * n) • DescentXi.base (D i y) = _
    by_cases hn : (n : ℂ) = 0
    · change _ = (n : ℂ)⁻¹ • _
      rw [hn, inv_zero, mul_zero]
    · rw [pow_two, mul_inv, mul_assoc, inv_mul_cancel₀ hn, mul_one]
  intro hp hc hm href ht hcomp hfix hxi F _ _ V E L x hw hfin hd
  have htr := ht hp hc hm E L x hw hfin
  have hs := htr.1
  have hcount := (href hp hc hm E L x hw hs).1
  -- The zero test suffices for the fixed component identification on each triple.
  have ho (p) (hpx : p ∈ (E.H E.i).fibre x) (t : L.Triple p) : order L p t =
      components E.P E.D (E.child (L.q t.1)) t.2.val.classOf := by
    obtain ⟨B, M, hlocal⟩ := hd p hpx
    obtain ⟨r, A, _, hcov, _⟩ := hlocal (B.π t) ⟨t, rfl⟩
    obtain ⟨_, _, _, _, I, G, gI, gG, aI, aG, U, C, ⟨diagram⟩, ⟨proj⟩⟩ := hcov
    let j := L.q t.1
    obtain ⟨e⟩ := (hxi hcomp hfix E.P (E.child j) (E.H (E.child j).val) t.2.val
      t.2.property.1.1 (E.D (E.child j) t.2.val.classOf) (E.R (E.child j).val) C diagram proj).1
    exact (Nat.card_congr e).symm
  have hsub (p) (hpx : p ∈ (E.H E.i).fibre x) : scaledRefined L p = L.refined p - excess L p := by
    obtain ⟨B, M, _⟩ := hd p hpx
    have h := htr.2 p hpx
    let _ : ∀ t, Fintype (L.admissible p t) := fun t => (h.1 t).fintype
    exact DescentReciprocal.scaledRefined_eq_sub_excess L p B (h.2 B.Y B.π).1 (ho p hpx)
  have hn := (hp F E.C (E.H E.i)).2.2.1 x
  obtain ⟨r, hr, rfl⟩ := hn
  have hf := ((hc F E.C (E.H E.i) r hr).2.2 (hw _)).1
  have ht := total L r.classOf hp hc hm hw hs hf
  let s := (E.H E.i).fibre r.classOf
  have hcard : Nat.card s = hf.toFinset.card := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset, hf.coe_toFinset]
  have hs' : (Nat.card s : ℂ) ≠ 0 := by
    rw [hcard]
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr
      ⟨r, hf.mem_toFinset.mpr ⟨hr, rfl⟩⟩).ne'
  have hw' : (Nat.card E.C.W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have mul (p : Pair E.C) (h : p ∈ s) :
      (Nat.card E.C.W : ℂ) * (Nat.card s : ℂ)⁻¹ * (weight (E.H E.i) p)⁻¹ = 1 := by
    have e := ((hc F E.C (E.H E.i) p h.1).2.2 (hw _)).2
    rw [h.2] at e
    have he : (Nat.card s : ℂ) * weight (E.H E.i) p = Nat.card E.C.W := by
      rw [weight, ← mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul]
      exact congrArg Nat.cast e
    rw [mul_assoc, mul_comm _ (weight _ _)⁻¹, ← mul_inv_rev, he, mul_inv_cancel₀ hw']
  -- Multiply by the Weyl order before interchanging the pair and torus sums.
  have havg : expansion E.P E.R E.D E.i r.classOf =
      (Nat.card s : ℂ)⁻¹ • ∑ᶠ p ∈ s, scaledRefined L p := by
    apply smul_right_injective E.Space hw'
    dsimp only
    rw [← forget_sum L _ hcount, finite_sum hf, smul_smul, Finset.smul_sum]
    trans ∑ t, ∑ p ∈ hf.toFinset, scaledSummand L p t
    · exact Finset.sum_congr rfl fun t _ => ((finite_sum hf _).symm.trans (ht t)).symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p h => ?_
    rw [scaledRefined, smul_smul, mul p (hf.mem_toFinset.mp h), one_smul]
  refine ⟨ho, ?_, ?_⟩
  · rw [havg]
    exact congrArg ((Nat.card s : ℂ)⁻¹ • ·) (finsum_mem_congr rfl hsub)
  intro he
  have he' : ∀ p ∈ s, scaledRefined L p = (E.P.data E.i).invariant r.classOf := by
    intro p hp
    rw [hsub p hp, he p hp, add_sub_cancel_right]
  rw [havg, finite_sum hf]
  have hsum := Finset.sum_congr (s₁ := hf.toFinset) (s₂ := hf.toFinset) rfl
    (f := scaledRefined L) (g := fun _ => (E.P.data E.i).invariant r.classOf)
    (fun p hp => he' p (hf.mem_toFinset.mp hp))
  rw [hsum, Finset.sum_const, ← hcard, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hs']

end Langlands.Stabilization.Descent
