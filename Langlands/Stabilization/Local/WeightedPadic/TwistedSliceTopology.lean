import Langlands.TraceFormula.TwistedSupportCompact
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-! # Open and closed tubes for a right action -/

noncomputable section
open Topology Set Filter
namespace Langlands.Stabilization.Local.WeightedPadic.SliceTopology
open QuotientIntegration

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]

/-- Right action, written as a map on the product. -/
structure Action (G X : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace X] where
  act : G × X → X
  continuous : Continuous act
  one : ∀ x, act (1, x) = x
  mul : ∀ g h x, act (g * h, x) = act (h, act (g, x))

namespace Action
variable (a : Action G X) (C : Subgroup G)

def tube (R : Set X) : Set X := a.act '' (univ ×ˢ R)

/-- Compact bounds on the possible cosets over a compact set. -/
def bounded (R : Set X) : Prop :=
  ∀ K : Set X, IsCompact K → ∃ T : Set (LeftQuotient C), IsCompact T ∧
    ∀ z ∈ R, ∀ g, a.act (g, z) ∈ K → leftQuotientMap C g ∈ T

lemma act_inv (g : G) (x : X) : a.act (g⁻¹, a.act (g, x)) = x := by
  rw [← a.mul, mul_inv_cancel, a.one]

lemma act_inv' (g : G) (x : X) : a.act (g, a.act (g⁻¹, x)) = x := by
  rw [← a.mul, inv_mul_cancel, a.one]

lemma mem_interior_tube {R : Set X} {x : X} (h : x ∈ interior (a.tube R)) (g : G) :
    a.act (g, x) ∈ interior (a.tube R) := by
  have ht : Tendsto (fun y => a.act (g⁻¹, y)) (𝓝 (a.act (g, x))) (𝓝 x) := by
    have hc : Continuous (fun y : X => a.act (g⁻¹, y)) :=
      a.continuous.comp (continuous_const.prodMk continuous_id)
    simpa only [a.act_inv] using hc.tendsto (a.act (g, x))
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [ht (mem_interior_iff_mem_nhds.mp h)] with y hy
  obtain ⟨⟨k, z⟩, hz, e⟩ := hy
  exact ⟨(k * g, z), hz, (a.mul k g z).trans ((congrArg (fun w => a.act (g, w)) e).trans
    (a.act_inv' g y))⟩

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space X] [LocallyCompactSpace X]

/-- Closedness can be tested on the inverse image on the slice, because
compact subsets of the tube have a compact set of representatives. -/
lemma closed_inter {R : Set X} (stable : ∀ c ∈ C, ∀ x ∈ R, a.act (c, x) ∈ R)
    (bound : a.bounded C R) (B : Set X) (hB : IsClosed ((univ ×ˢ R) ∩ a.act ⁻¹' B)) :
    IsClosed (a.tube R ∩ B) := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
  obtain ⟨T, hT, ht⟩ := bound K hK
  have hq := leftQuotient_isOpenQuotientMap C
  obtain ⟨L, hL, hl⟩ := TraceFormula.exists_isCompact_subset_image_of_isOpenMap
    hq.isOpenMap hq.surjective hT
  let b : G × X → G × X := fun p => (p.1, a.act (p.1⁻¹, p.2))
  have hb : Continuous b := continuous_fst.prodMk
    (a.continuous.comp (continuous_fst.inv.prodMk continuous_snd))
  let D := (L ×ˢ K) ∩ b ⁻¹' ((univ ×ˢ R) ∩ a.act ⁻¹' B)
  have hD : IsCompact D := (hL.prod hK).inter_right (hB.preimage hb)
  have hxD : x ∉ Prod.snd '' D := by
    rintro ⟨⟨g, y⟩, ⟨_, ⟨⟨_, hr⟩, hy⟩⟩, rfl⟩
    change a.act (g, a.act (g⁻¹, y)) ∈ B at hy
    rw [a.act_inv'] at hy
    exact hx ⟨⟨(g, a.act (g⁻¹, y)), ⟨trivial, hr⟩, a.act_inv' g y⟩, hy⟩
  filter_upwards [hKx, (hD.image continuous_snd).isClosed.isOpen_compl.mem_nhds hxD]
    with y hy hn
  rintro ⟨⟨⟨g, z⟩, ⟨_, hz⟩, rfl⟩, hyB⟩
  obtain ⟨l, hll, he⟩ := hl (ht z hz g hy)
  have hc : g * l⁻¹ ∈ C := QuotientGroup.rightRel_apply.mp (Quotient.exact he)
  apply hn
  refine ⟨(l, a.act (g, z)), ⟨⟨hll, hy⟩, ⟨⟨trivial, ?_⟩, ?_⟩⟩, rfl⟩
  · change a.act (l⁻¹, a.act (g, z)) ∈ R
    rw [← a.mul]
    exact stable _ hc _ hz
  · change a.act (l, a.act (l⁻¹, a.act (g, z))) ∈ B
    rwa [a.act_inv']

lemma closed_tube {R : Set X} (hR : IsClosed R)
    (stable : ∀ c ∈ C, ∀ x ∈ R, a.act (c, x) ∈ R) (bound : a.bounded C R) :
    IsClosed (a.tube R) := by
  simpa using a.closed_inter C stable bound univ (by simp [isClosed_univ.prod hR])

lemma open_piece {R : Set X} (hR : IsClosed R)
    (stable : ∀ c ∈ C, ∀ x ∈ R, a.act (c, x) ∈ R) (bound : a.bounded C R)
    (transport : ∀ x ∈ R, ∀ g, a.act (g, x) ∈ R → g ∈ C)
    {O : Set (G × X)} (hO : IsOpen O)
    (hi : ∀ p ∈ O, p.2 ∈ R → p.2 ∈ interior (a.tube R)) :
    IsOpen (a.act '' ((univ ×ˢ R) ∩ O)) := by
  let B := a.act '' ((univ ×ˢ R) ∩ O)
  have e : (univ ×ˢ R) ∩ a.act ⁻¹' Bᶜ =
      (univ ×ˢ R) ∩ ⋂ c : C, (fun p : G × X => ((c.val)⁻¹ * p.1, a.act (c.val, p.2))) ⁻¹' Oᶜ := by
    ext ⟨g, x⟩
    refine and_congr_right fun hx => ?_
    constructor
    · intro hn
      refine mem_iInter.mpr fun c h => hn ?_
      refine ⟨(c.val⁻¹ * g, a.act (c.val, x)), ⟨⟨trivial, stable _ c.property _ hx.2⟩, h⟩, ?_⟩
      rw [← a.mul, mul_inv_cancel_left]
    · rintro h ⟨⟨k, y⟩, ⟨⟨_, hy⟩, ho⟩, he⟩
      have e' : a.act (g * k⁻¹, x) = y := by
        change a.act (k, y) = a.act (g, x) at he
        rw [a.mul, ← he, a.act_inv]
      have hc := transport x hx.2 (g * k⁻¹) (e'.symm ▸ hy)
      apply mem_iInter.mp h (⟨_, hc⟩ : C)
      change ((g * k⁻¹)⁻¹ * g, a.act (g * k⁻¹, x)) ∈ O
      rwa [e', mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  have hc : IsClosed (a.tube R ∩ Bᶜ) := by
    apply a.closed_inter C stable bound
    rw [e]
    refine (isClosed_univ.prod hR).inter (isClosed_iInter fun c => hO.isClosed_compl.preimage ?_)
    exact (continuous_const.mul continuous_fst).prodMk
      (a.continuous.comp (continuous_const.prodMk continuous_snd))
  have hs : B ⊆ interior (a.tube R) := by
    rintro _ ⟨⟨g,x⟩, ⟨h, ho⟩, rfl⟩
    exact a.mem_interior_tube (hi _ ho h.2) g
  have eq : B = interior (a.tube R) ∩ (a.tube R ∩ Bᶜ)ᶜ := by
    ext x
    exact ⟨fun h => ⟨hs h, fun h' => h'.2 h⟩,
      fun h => by_contra fun hn => h.2 ⟨interior_subset h.1, hn⟩⟩
  change IsOpen B
  rw [eq]
  exact isOpen_interior.inter hc.isOpen_compl

/-- Parametrize a relatively open slice which stays in the interior of the larger tube. -/
lemma open_chart {R : Set X} (hR : IsClosed R)
    (stable : ∀ c ∈ C, ∀ x ∈ R, a.act (c, x) ∈ R) (bound : a.bounded C R)
    (transport : ∀ x ∈ R, ∀ g, a.act (g, x) ∈ R → g ∈ C)
    {Y : Type*} [TopologicalSpace Y] {e : Y → X} (he : IsEmbedding e)
    {D : Set X} (hD : IsOpen D) (hr : range e = R ∩ D)
    (hi : range e ⊆ interior (a.tube R)) :
    IsOpenMap (fun p : G × Y => a.act (p.1, e p.2)) := by
  intro U hU
  obtain ⟨O, ho, rfl⟩ := (IsInducing.id.prodMap he.isInducing).isOpen_iff.mp hU
  have h := ho.inter (hD.preimage (continuous_snd (X := G)))
  have hopen := a.open_piece C hR stable bound transport h
    (fun p hp hpr => hi (hr.symm ▸ show p.2 ∈ R ∩ D from ⟨hpr, hp.2⟩))
  convert hopen using 1
  ext t
  constructor
  · rintro ⟨⟨g,y⟩, hy, rfl⟩
    have hmem : e y ∈ R ∩ D := hr ▸ mem_range_self y
    exact ⟨(g, e y), ⟨⟨trivial, hmem.1⟩, hy, hmem.2⟩, rfl⟩
  · rintro ⟨⟨g,x⟩, ⟨⟨_, hx⟩, ho', hd⟩, rfl⟩
    obtain ⟨y,rfl⟩ : x ∈ range e := hr.symm ▸ (show x ∈ R ∩ D from ⟨hx, hd⟩)
    exact ⟨(g,y), ho', rfl⟩

end Action

variable (C : Subgroup G) {J : Type*} [Group J] (j : J →* G)

/-- The part of a set which stays inside it under the whole centralizer. -/
def core (D : Set G) : Set G := {z | ∀ c : C, c.val⁻¹ * z * c.val ∈ D}

omit [TopologicalSpace G] in
lemma core_subset (D : Set G) : core C D ⊆ D := by
  intro z hz
  simpa using hz 1

omit [TopologicalSpace G] in
lemma core_stable {D : Set G} {c : G} (hc : c ∈ C) {z : G} (hz : z ∈ core C D) :
    c⁻¹ * z * c ∈ core C D := by
  intro b
  simpa only [Subgroup.coe_mul, mul_inv_rev, mul_assoc] using hz (⟨c,hc⟩ * b)

variable [IsTopologicalGroup G]

lemma core_closed {D : Set G} (hD : IsClosed D) : IsClosed (core C D) := by
  rw [core, ofPred_forall]
  exact isClosed_iInter fun c => hD.preimage
    ((continuous_const.mul continuous_id).mul continuous_const)

lemma core_open {D : Set G} (hD : ∃ O : Set G, IsOpen O ∧ D = (C : Set G) ∩ O)
    (fin : Finite (C ⧸ j.range.subgroupOf C))
    (stable : ∀ h ∈ j.range, ∀ z ∈ D, h⁻¹ * z * h ∈ D) :
    ∃ O : Set G, IsOpen O ∧ core C D = (C : Set G) ∩ O := by
  obtain ⟨O, ho, hdo⟩ := hD
  let N := j.range.subgroupOf C
  let P (q : C ⧸ N) := (fun z => q.out.val⁻¹ * z * q.out.val) ⁻¹' O
  have : Finite (C ⧸ N) := fin
  refine ⟨⋂ q, P q, isOpen_iInter_of_finite (fun q => ho.preimage
    ((continuous_const.mul continuous_id).mul continuous_const)), ?_⟩
  ext z
  constructor
  · intro hz
    exact ⟨(show z ∈ (C : Set G) ∩ O from hdo ▸ core_subset C D hz).1,
      mem_iInter.mpr fun q => (show q.out.val⁻¹ * z * q.out.val ∈ (C : Set G) ∩ O
        from hdo ▸ hz q.out).2⟩
  · rintro ⟨hz, hp⟩ b
    let q : C ⧸ N := QuotientGroup.mk b
    have hn : q.out⁻¹ * b ∈ N := QuotientGroup.eq.mp (Quotient.out_eq q)
    have hm : q.out.val⁻¹ * z * q.out.val ∈ D := by
      rw [hdo]
      exact ⟨C.mul_mem (C.mul_mem (C.inv_mem q.out.property) hz) q.out.property,
        mem_iInter.mp hp q⟩
    have ht := stable (q.out.val⁻¹ * b.val) hn _ hm
    simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using ht

lemma image_open [TopologicalSpace J] (hj : IsClosedEmbedding j) (le : j.range ≤ C)
    (fin : Finite (C ⧸ j.range.subgroupOf C)) {V : Set J} (hV : IsOpen V) :
    ∃ O : Set G, IsOpen O ∧ j '' V = (C : Set G) ∩ O := by
  let N := j.range.subgroupOf C
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hn : IsOpen (N : Set C) := N.isOpen_of_isClosed_of_finiteIndex
    (hj.isClosed_range.preimage continuous_subtype_val)
  obtain ⟨P, hp, ep⟩ := IsInducing.subtypeVal.isOpen_iff.mp hn
  obtain ⟨Q, hq, eq⟩ := hj.isInducing.image_eq_isOpen_inter_range hV
  refine ⟨P ∩ Q, hp.inter hq, ?_⟩
  rw [eq]
  ext z
  have h (hz : z ∈ C) : z ∈ P ↔ z ∈ range j := by
    exact Set.ext_iff.mp ep ⟨z,hz⟩
  exact ⟨fun ⟨hq', hm⟩ => ⟨le hm, (h (le hm)).mpr hm, hq'⟩,
    fun ⟨hz,hp',hq'⟩ => ⟨hq', (h hz).mp hp'⟩⟩

end Langlands.Stabilization.Local.WeightedPadic.SliceTopology
