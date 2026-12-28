import Langlands.Endoscopy.Rigid.Global.TateTower

/-! # Products over places and the order of a local kernel -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.Index.TateTower

open NumberField Galois

universe u

variable {F : Type u} [Field F] [NumberField F]
    (ι : PlaceEmbeddings F (AlgebraicClosure F)) {i j : Index F} (h : i ≤ j) (v : Place F)

local notation "P" => quotMap (And.left h)
local notation "Q" => j.level.Quot
local notation "U" => j.Above ι v
local notation "W" => i.Above ι v
local notation "δ" => j.incl ι v

/-- Projection from a place in the larger field to the corresponding smaller place. -/
def project (a : U) : W := QuotientGroup.mk (P ((j.tateSection ι v).rep a))

theorem project_mk (q : Q) : project ι h v (QuotientGroup.mk q) = QuotientGroup.mk (P q) := by
  apply QuotientGroup.eq.mpr
  rw [← map_inv, ← map_mul]
  obtain ⟨d, hd⟩ := QuotientGroup.eq.mp ((j.tateSection ι v).proj (QuotientGroup.mk q))
  rw [← hd, quotMap_incl ι h]
  exact ⟨_, rfl⟩

theorem project_smul (q : Q) (a : U) : project ι h v (q • a) = P q • project ι h v a := by
  obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective a
  change project ι h v (QuotientGroup.mk (q * r)) = _
  rw [project_mk, project_mk, map_mul]
  rfl

open Classical in
/-- All places above a given smaller place, each taken once. -/
def aboveSet (a : W) : Finset U :=
  let _ := Fintype.ofFinite U
  Finset.univ.filter (fun b => project ι h v b = a)

theorem mem_over (b : U) (a : W) : b ∈ aboveSet ι h v a ↔ project ι h v b = a := by
  classical
  simp [aboveSet]

/-- The common multiplicity of a place in a quotient fibre. -/
def multiplicity : ℕ := (fibre (atPlace_le ι h v) 1).card

theorem exists_rep (a : U) (q : i.level.Quot)
    (ha : project ι h v a = QuotientGroup.mk q) :
    ∃ r : Q, QuotientGroup.mk r = a ∧ P r = q := by
  obtain ⟨d, hd⟩ := QuotientGroup.eq.mp ha
  have surj : Function.Surjective (quotMap (atPlace_le ι h v)) := by
    intro e
    obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective e
    exact ⟨QuotientGroup.mk τ, rfl⟩
  obtain ⟨d', rfl⟩ := surj d
  refine ⟨(j.tateSection ι v).rep a * δ d', ?_, ?_⟩
  · rw [QuotientGroup.mk_mul_of_mem _ (show δ d' ∈ (δ).range from ⟨_, rfl⟩)]
    exact (j.tateSection ι v).proj a
  · rw [map_mul, quotMap_incl ι h, hd, mul_inv_cancel_left]

open Classical in
theorem count_over (a : U) (q : i.level.Quot)
    (ha : project ι h v a = QuotientGroup.mk q) :
    ((fibre h.1 q).filter (fun r => (QuotientGroup.mk r : U) = a)).card =
      multiplicity ι h v := by
  obtain ⟨r, hr, hq⟩ := exists_rep ι h v a q ha
  symm
  refine Finset.card_bij (fun d _ => r * δ d) ?_ ?_ ?_
  · intro d hd
    rw [Finset.mem_filter, mem_fibre, map_mul, quotMap_incl ι h, (mem_fibre _ _ _).mp hd,
      map_one, mul_one, QuotientGroup.mk_mul_of_mem _ (show δ d ∈ (δ).range from ⟨_, rfl⟩)]
    exact ⟨hq, hr⟩
  · intro d _ e _ he
    exact j.incl_injective ι v (mul_left_cancel he)
  · intro s hs
    rw [Finset.mem_filter, mem_fibre] at hs
    obtain ⟨d, hd⟩ := QuotientGroup.eq.mp (hr.trans hs.2.symm)
    refine ⟨d, ?_, by rw [hd, mul_inv_cancel_left]⟩
    rw [mem_fibre]
    apply i.incl_injective ι v
    rw [← quotMap_incl ι h, hd, map_mul, map_inv, hq, hs.1, inv_mul_cancel, map_one]

variable {A : Type*} [CommMonoid A]

theorem prod_fibre (f : U → A) (q : i.level.Quot) :
    ∏ r ∈ fibre h.1 q, f (QuotientGroup.mk r) =
      ∏ a ∈ aboveSet ι h v (QuotientGroup.mk q), f a ^ multiplicity ι h v := by
  classical
  have hm (r : Q) (hr : r ∈ fibre h.1 q) :
      (QuotientGroup.mk r : U) ∈ aboveSet ι h v (QuotientGroup.mk q) := by
    rw [mem_over, project_mk, (mem_fibre _ _ _).mp hr]
  rw [← Finset.prod_fiberwise_of_maps_to hm]
  refine Finset.prod_congr rfl fun a ha => ?_
  rw [← count_over ι h v a q ((mem_over _ _ _ _ _).mp ha), ← Finset.prod_const]
  exact Finset.prod_congr rfl fun _ hr => congrArg f (Finset.mem_filter.mp hr).2

theorem prod_shift (f : U → A) (q : Q) (a : W) :
    ∏ b ∈ aboveSet ι h v a, f (q • b) = ∏ b ∈ aboveSet ι h v (P q • a), f b := by
  refine Finset.prod_bij' (fun b _ => q • b) (fun b _ => q⁻¹ • b) ?_ ?_
    (fun b _ => inv_smul_smul _ _) (fun b _ => smul_inv_smul _ _) (fun _ _ => rfl)
  · intro b hb
    rw [mem_over, project_smul, (mem_over _ _ _ _ _).mp hb]
  · intro b hb
    rw [mem_over, project_smul, (mem_over _ _ _ _ _).mp hb, map_inv, inv_smul_smul]

variable {ι}

theorem weighted_eq (f : j.PlacesAbove ι → A) (w : i.PlacesAbove ι) :
    weighted h f w = ∏ a ∈ aboveSet ι h w.1.val w.2,
      f ⟨⟨w.1.val, h.2 w.1.property⟩, a⟩ ^ multiplicity ι h w.1.val := by
  let g (a : j.Above ι w.1.val) := f ⟨⟨w.1.val, h.2 w.1.property⟩, a⟩
  have he := prod_fibre ι h w.1.val g (Quotient.out w.2)
  rw [QuotientGroup.out_eq'] at he
  refine Eq.trans ?_ he
  apply Finset.prod_congr rfl
  intro s _
  change g (QuotientGroup.mk (s * 1)) = g (QuotientGroup.mk s)
  rw [mul_one]

end Langlands.Endoscopy.Rigid.Global.Index.TateTower
