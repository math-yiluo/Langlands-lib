import Langlands.Stabilization.Descent.TripletSum
import Langlands.Stabilization.Descent.TripletMultiplicityProof
import Langlands.Stabilization.Descent.TripletCentreProof
import Langlands.Stabilization.Coefficient.LeviProof
import Mathlib.GroupTheory.GroupAction.Quotient

/-! # Orbit sizes and coefficient cancellation for the triplet sums -/

namespace Langlands.Stabilization.Descent

open Coefficient Endoscopy.Data Endoscopy.Parameter

namespace TripletSum

open scoped Pointwise

private theorem count {G I : Type*} [Group G] {P K T : Subgroup G}
    (h : IsTripletOrbit P K T I) (hn : T ≤ Subgroup.normalizer (K : Set _)) :
    Nat.card I = (T ⊔ K).relIndex P := by
  obtain ⟨act, i, ht, hs⟩ := h
  have ho : MulAction.orbit P i = Set.univ := Set.eq_univ_of_forall ht
  have he : MulAction.stabilizer P i = (T ⊔ K).subgroupOf P := by
    ext g
    rw [MulAction.mem_stabilizer_iff, hs, Subgroup.mem_subgroupOf, sup_comm]
    change _ ↔ g.val ∈ ((K ⊔ T : Subgroup G) : Set G)
    rw [Subgroup.coe_mul_of_right_le_normalizer_left _ _ hn]
    constructor
    · rintro ⟨k, hk, hkg⟩
      exact ⟨k, hk, _, hkg, mul_inv_cancel_left k _⟩
    · rintro ⟨k, hk, t, ht', heq⟩
      exact ⟨k, hk, by rwa [← heq, inv_mul_cancel_left]⟩
  have hc := Nat.card_congr (MulAction.orbitEquivQuotientStabilizer P i)
  rw [ho, Nat.card_congr (Equiv.Set.univ I), he] at hc
  exact hc

private theorem twoCounts {J Y : Type*} {m n : ℕ} (r : J → Y)
    (hm : Nat.card Y = m) (hn : ∀ y, Nat.card {j // r j = y} = n)
    (h : m * n ≠ 0) : Nat.card J = m * n := by
  classical
  have : Finite Y := by
    apply Nat.finite_of_card_ne_zero
    rw [hm]
    exact left_ne_zero_of_mul h
  let := Fintype.ofFinite Y
  have : ∀ y, Finite {j // r j = y} := fun y =>
    Nat.finite_of_card_ne_zero ((hn y).symm ▸ right_ne_zero_of_mul h)
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv r), Nat.card_sigma]
  simp only [hn, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, hm]

private theorem cancel {w w' n m d e : ℕ} {a b c : ℚ}
    (hw : w ≠ 0) (hw' : w' ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hc : 0 < c)
    (h : w * n * e = w' * m * d) (hr : a * c⁻¹ * b⁻¹ = (d : ℚ)⁻¹ * e) :
    (n : ℚ) * (a / w') = (m : ℚ) * (b * c / w) := by
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have he' : (e : ℚ) ≠ 0 := by exact_mod_cast he
  have hb : b ≠ 0 := by
    intro hb
    rw [hb, inv_zero, mul_zero] at hr
    exact mul_ne_zero (inv_ne_zero hd') he' hr.symm
  have ha : a * (d : ℚ) = (b * c) * e := by
    rw [mul_inv_eq_iff_eq_mul₀ hb, mul_inv_eq_iff_eq_mul₀ hc.ne'] at hr
    rw [hr]
    field_simp
  have h' : (w : ℚ) * n * e = (w' : ℚ) * m * d := by exact_mod_cast h
  rw [← mul_div_assoc, ← mul_div_assoc,
    div_eq_div_iff (by exact_mod_cast hw') (by exact_mod_cast hw)]
  apply mul_right_cancel₀ hd'
  calc
    _ = (w : ℚ) * n * (a * d) := by ring
    _ = (w : ℚ) * n * e * (b * c) := by rw [ha]; ring
    _ = _ := by rw [h']; ring

universe u

private theorem block (levi : CoefficientLeviDescentStatement.{u})
    {F : Type} [Field F] [NumberField F] {W : Type u} [Group W] [TopologicalSpace W]
    (d : TripletBlock F W) {I J Y : Type*} (r : J → Y) (h : d.Presents I r) :
    Finite I ∧ Finite J ∧ Nat.card I * d.firstWeight = Nat.card J * d.secondWeight := by
  obtain ⟨X, Γ, g, f, ⟨C⟩⟩ := d.torus
  have hz := (tripletCentre d.D d.E d.ι C).2
  obtain ⟨hn, hm, _, _, _, hrel⟩ := tripletMultiplicity d.D d.E d.ι d.injective d.N d.T
    d.levi_le d.normalizes d.le_normalizer d.le_aut d.normalizesEndoscopic d.levi_aut
    d.endoscopic_le d.fixed_le d.fixed_levi d.fixed_inter ((inf_le_inf_left _ d.le_aut).trans hz)
    d.finiteAut d.finiteLeviAut d.finiteWeyl d.finiteEndoscopicWeyl
  obtain ⟨hi, hy, hj⟩ := h
  have h₁ := count hi (d.le_aut.trans
    ((Subgroup.normal_subgroupOf_iff_le_normalizer d.D.dual_le_aut).mp inferInstance))
  have h₂ := count hy (d.le_normalizer.trans d.normalizes)
  have hfixed : d.R.dual ≤ Subgroup.normalizer (fixedG d.R : Set _) := by
    apply le_trans _ (Subgroup.centralizer_le_normalizer _)
    intro x hx
    refine Subgroup.mem_centralizer_iff.mpr fun z hz' => ?_
    exact congrArg Prod.fst (Subgroup.mem_centralizer_iff.mp hz'.2 (x, 1) hx).symm
  have h₃ := twoCounts r h₂ (fun y => count (hj y)
    (inf_le_right.trans ((Subgroup.map_mono hfixed).trans (Subgroup.le_normalizer_map d.ι)))) hm
  refine ⟨Nat.finite_of_card_ne_zero (h₁.symm ▸ hn), Nat.finite_of_card_ne_zero (h₃.symm ▸ hm), ?_⟩
  obtain ⟨_, _, _, _, hc, hr⟩ := levi d.A d.B d.reductive d.cartan d.leviReductive
    d.leviCartan d.restriction d.endoscopicRestriction
  rw [h₁, h₃]
  exact cancel d.finiteWeyl d.finiteEndoscopicWeyl d.finiteAut d.finiteLeviAut hc hrel hr

private theorem finiteOfFibres {I O : Type*} [Finite O] (p : I → O)
    (h : ∀ o, Finite {i // p i = o}) : Finite I := by
  exact Finite.of_equiv _ (Equiv.sigmaFiberEquiv p)

private theorem sumFibres {I O : Type*} [Finite I] [Finite O] (p : I → O) (f : O → ℂ) :
    ∑ᶠ i, f (p i) = ∑ᶠ o, (Nat.card {i // p i = o} : ℂ) * f o := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite O
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Equiv.sum_comp (Equiv.sigmaFiberEquiv p), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun o _ => ?_
  change (∑ i : {i // p i = o}, f (p i.val)) = _
  have hp : ∀ i : {i // p i = o}, p i.val = o := fun i => i.property
  simp only [hp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card]

end TripletSum

open TripletSum

universe u v w x y

/-- The comparison of the triplet sums using the Levi coefficient identity. -/
theorem tripletSum : TripletSumStatement.{u,v,w,x,y} := by
  intro F _ _ W _ _ O I J _ d p q Y r h
  have hb := fun o => block coefficientLeviDescent (d o) (r o) (h o)
  have : Finite I := finiteOfFibres p fun o => (hb o).1
  have : Finite J := finiteOfFibres q fun o => (hb o).2.1
  refine ⟨inferInstance, inferInstance, fun o => (hb o).2.2, fun f => ?_⟩
  rw [sumFibres p (fun o => ((d o).firstWeight : ℂ) * f o),
    sumFibres q (fun o => ((d o).secondWeight : ℂ) * f o)]
  apply finsum_congr
  intro o
  rw [← mul_assoc, ← mul_assoc]
  exact congrArg (· * f o) (by exact_mod_cast (hb o).2.2)

end Langlands.Stabilization.Descent
