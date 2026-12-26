import Langlands.Endoscopy.Tempered.OpenHeredityStatement

/-! # Transport of Bruhat cells and their stabilizers along an open embedding -/
noncomputable section

namespace Langlands.Endoscopy.Tempered
open Induction Whittaker _root_.Topology

universe h g

namespace InducedWhittaker.OpenModel

variable {H : Type h} [Group H] [TopologicalSpace H]
  {G : Type g} [Group G] [TopologicalSpace G]
  {B V : Subgroup H} {P U : Subgroup G} (D : OpenModel B V P U)

private theorem continuous_inc : Continuous D.inc :=
  IsInducing.subtypeVal.continuous_iff.mpr (D.openMap.continuous.comp continuous_subtype_val)

private theorem continuous_unipotent : Continuous D.unipotent := by
  apply IsInducing.subtypeVal.continuous_iff.mpr
  exact (D.openMap.continuous.comp (continuous_subtype_val (p := fun x => x ∈ V))).congr
    (fun x => (D.commutes x).symm)

private theorem continuous_inverse : Continuous D.unipotent.symm := by
  apply IsInducing.subtypeVal.continuous_iff.mpr
  apply D.openMap.toIsEmbedding.toIsInducing.continuous_iff.mpr
  have h : D.e ∘ (Subtype.val ∘ D.unipotent.symm) = Subtype.val := by
    funext u
    simp only [Function.comp_apply, ← D.commutes, MulEquiv.apply_symm_apply]
  exact Continuous.congr continuous_subtype_val (congrFun h.symm)

include D in
private theorem limit (h : Jacquet.Localization.IsLimitOfCompactSubgroups V) :
    Jacquet.Localization.IsLimitOfCompactSubgroups U := by
  intro C hC
  obtain ⟨K, hK, hsub⟩ := h _ (hC.image D.continuous_inverse)
  refine ⟨K.map D.unipotent.toMonoidHom, hK.image D.continuous_unipotent, ?_⟩
  intro u hu
  exact ⟨D.unipotent.symm u, hsub (Set.mem_image_of_mem _ hu), D.unipotent.apply_symm_apply u⟩

private def translate (p : P) (x : H) := p.val * D.e x

private def lift (p : P) (a : B × V) : P × U := (p * D.inc a.1, D.unipotent a.2)

private theorem cell_lift (p : P) (w : H) (a : B × V) :
    cellMap P U (D.e w) (D.lift p a) = D.translate p (cellMap B V w a) := by
  change (p.val * D.e a.1.val) * D.e w * (D.unipotent a.2).val =
    p.val * D.e (a.1.val * w * a.2.val)
  simp only [D.commutes, map_mul, mul_assoc]

private theorem mem_iff (p : P) (w x : H) :
    D.translate p x ∈ Set.range (cellMap P U (D.e w)) ↔ x ∈ Set.range (cellMap B V w) := by
  constructor
  · rintro ⟨⟨a, u⟩, h⟩
    obtain ⟨v, rfl⟩ := D.unipotent.surjective u
    change a.val * D.e w * (D.unipotent v).val = p.val * D.e x at h
    rw [D.commutes] at h
    have hb : x * (w * v.val)⁻¹ ∈ B := by
      apply (D.preimage _).mp
      have he : D.e (x * (w * v.val)⁻¹) = p.val⁻¹ * a.val := by
        rw [map_mul, map_inv, map_mul, ← inv_mul_cancel_left p.val (D.e x), ← h]
        group
      rw [he]
      exact P.mul_mem (P.inv_mem p.property) a.property
    refine ⟨(⟨_, hb⟩, v), ?_⟩
    change x * (w * v.val)⁻¹ * w * v.val = x
    group
  · rintro ⟨a, rfl⟩
    exact ⟨D.lift p a, D.cell_lift p w a⟩

variable [IsTopologicalGroup G]

private theorem translate_open (p : P) : IsOpenMap (D.translate p) :=
  (isOpenMap_mul_left p.val).comp D.openMap.isOpenMap

private theorem open_of_preimage {S : Set G} (h : ∀ p, IsOpen (D.translate p ⁻¹' S)) :
    IsOpen S := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨p, y, rfl⟩ := D.cover x
  exact ⟨_, Set.image_preimage_subset (D.translate p) S, D.translate_open p _ (h p), y, hx, rfl⟩

include D in
private theorem closed_parabolic (h : IsClosed (B : Set H)) : IsClosed (P : Set G) := by
  apply isOpen_compl_iff.mp
  apply D.open_of_preimage
  intro p
  have hP : D.translate p ⁻¹' (P : Set G) = (B : Set H) := by
    ext x
    change p.val * D.e x ∈ P ↔ x ∈ B
    rw [P.mul_mem_cancel_left p.property, D.preimage]
  rw [Set.preimage_compl, hP]
  exact h.isOpen_compl

include D in
private theorem closed_unipotent (h : IsClosed (V : Set H)) : IsClosed (U : Set G) := by
  have he : IsClosedEmbedding D.e :=
    ⟨D.openMap.toIsEmbedding, D.e.range.isClosed_of_isOpen D.openMap.isOpen_range⟩
  have hu : D.e '' (V : Set H) = (U : Set G) := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact D.commutes ⟨v, hv⟩ ▸ (D.unipotent ⟨v, hv⟩).property
    · intro h
      obtain ⟨v, hv⟩ := D.unipotent.surjective ⟨u, h⟩
      exact ⟨v.val, v.property, (D.commutes v).symm.trans (congrArg Subtype.val hv)⟩
  rw [← hu]
  exact he.isClosedMap _ h

private theorem open_cell (w : H) (h : IsOpenMap (Set.rangeFactorization (cellMap B V w))) :
    IsOpenMap (Set.rangeFactorization (cellMap P U (D.e w))) := by
  intro W hW
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨⟨p, u⟩, hpu, rfl⟩
  obtain ⟨v, rfl⟩ := D.unipotent.surjective u
  have hL : Continuous (D.lift p) :=
    (continuous_const.mul (D.continuous_inc.comp continuous_fst)).prodMk
      (D.continuous_unipotent.comp continuous_snd)
  obtain ⟨O, hO, hpre⟩ := IsInducing.subtypeVal.isOpen_iff.mp (h _ (hW.preimage hL))
  refine ⟨Subtype.val ⁻¹' (D.translate p '' O), ?_,
    (D.translate_open p _ hO).preimage continuous_subtype_val, ?_⟩
  · rintro ⟨y, hy⟩ ⟨x, hx, hxy⟩
    change D.translate p x = y at hxy
    subst y
    have hm := (D.mem_iff p w x).mp hy
    have hi : (⟨x, hm⟩ : Set.range (cellMap B V w)) ∈ Subtype.val ⁻¹' O := hx
    rw [hpre] at hi
    obtain ⟨a, ha, he⟩ := hi
    refine ⟨D.lift p a, ha, Subtype.ext ?_⟩
    exact (D.cell_lift p w a).trans (congrArg (D.translate p) (congrArg Subtype.val he))
  · have ha : (1, v) ∈ D.lift p ⁻¹' W := by
      change (p * D.inc 1, D.unipotent v) ∈ W
      simpa using hpu
    have hx := Set.mem_image_of_mem (Set.rangeFactorization (cellMap B V w)) ha
    rw [← hpre] at hx
    refine ⟨cellMap B V w (1, v), hx, ?_⟩
    rw [← D.cell_lift]
    simp [lift]

private theorem bruhat {w : H} (h : HasBruhatCells B V w) : HasBruhatCells P U (D.e w) := by
  obtain ⟨n, r, hr, hc, hd, ho, hm⟩ := h
  refine ⟨n, D.e ∘ r, congrArg D.e hr, ?_, ?_, ?_, fun i => D.open_cell _ (hm i)⟩
  · intro x
    obtain ⟨p, y, rfl⟩ := D.cover x
    obtain ⟨i, hi⟩ := hc y
    exact ⟨i, (D.mem_iff p _ _).mpr hi⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    obtain ⟨p, y, rfl⟩ := D.cover x
    exact Set.disjoint_left.mp (hd i j hij) ((D.mem_iff p _ _).mp hi) ((D.mem_iff p _ _).mp hj)
  · intro i
    apply D.open_of_preimage
    intro p
    simpa only [Set.preimage_ofPred_eq, Function.comp_apply, D.mem_iff] using ho i

omit [IsTopologicalGroup G] in
private theorem stabilizer (p : P) (w : H) (v : V)
    (h : p.val * D.e w = D.e w * (D.unipotent v).val) :
    ∃ b : B, D.inc b = p ∧ b.val * w = w * v.val := by
  rw [D.commutes] at h
  have he : D.e (w * v.val * w⁻¹) = p.val := by
    rw [map_mul, map_inv, map_mul, ← h, mul_inv_cancel_right]
  have hb : w * v.val * w⁻¹ ∈ B := (D.preimage _).mp (he.symm ▸ p.property)
  exact ⟨⟨_, hb⟩, Subtype.ext he, inv_mul_cancel_right _ _⟩

end InducedWhittaker.OpenModel

open InducedWhittaker

/-- Pass the geometric hypotheses for Whittaker heredity through the open embedding. -/
theorem openHeredity : OpenHeredityStatement.{h,g} := by
  intro H M₀ _ _ _ _ G M _ _ _ _ B V P U D q₀ q δ₀ δ χ₀ χ N₀ N ψ₀ ψ j hq hδ hχ hψ h
  obtain ⟨hB, hV, ⟨C, hC, hc⟩, hlim, hker, w, hw, hs, ht, ha⟩ := h
  refine ⟨D.closed_parabolic hB, D.closed_unipotent hV, ⟨D.e '' C, hC.image D.openMap.continuous,
    ?_⟩, D.limit hlim, ?_, D.e w, D.bruhat hw, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨p, y, rfl⟩ := D.cover x
    obtain ⟨b, z, hz, rfl⟩ := hc y
    refine ⟨p * D.inc b, D.e z, Set.mem_image_of_mem _ hz, ?_⟩
    change p.val * D.e b.val * D.e z = p.val * D.e (b.val * z)
    rw [map_mul, mul_assoc]
  · have hk : (χ.ker : Set U) = D.unipotent.symm ⁻¹' (χ₀.ker : Set V) := by
      ext u
      change χ u = 1 ↔ χ₀ (D.unipotent.symm u) = 1
      rw [← hχ, MulEquiv.apply_symm_apply]
    rw [hk]
    exact hker.preimage D.continuous_inverse
  · intro p u hp
    obtain ⟨v, rfl⟩ := D.unipotent.surjective u
    obtain ⟨b, rfl, hb⟩ := D.stabilizer p w v hp
    obtain ⟨hd, hm, he⟩ := hs b v hb
    let m : N₀ := ⟨q₀ b, hm⟩
    have eq := hq b m rfl
    refine ⟨(hδ b).trans hd, eq.symm ▸ (j m).property, ?_⟩
    rw [show (⟨q (D.inc b), _⟩ : N) = j m from Subtype.ext eq, hψ, hχ]
    exact he
  · intro m
    obtain ⟨n, rfl⟩ := j.surjective m
    obtain ⟨b, v, hb, hn⟩ := ht n
    refine ⟨D.inc b, D.unipotent v, ?_, hq b n hn⟩
    change D.e b.val * D.e w = D.e w * (D.unipotent v).val
    rw [D.commutes, ← map_mul, ← map_mul, hb]
  · intro x hx
    obtain ⟨p, y, rfl⟩ := D.cover x
    obtain ⟨b, v, hb, hd, he, hv⟩ := ha y (mt (D.mem_iff p w y).mpr hx)
    have hq1 : q (D.inc b) = 1 := by simpa using hq b 1 he
    refine ⟨p * D.inc b * p⁻¹, D.unipotent v, ?_, ?_, ?_, by rwa [hχ]⟩
    · change p.val * D.e b.val * p.val⁻¹ * (p.val * D.e y) =
        p.val * D.e y * (D.unipotent v).val
      rw [D.commutes, mul_assoc (p.val * D.e b.val), inv_mul_cancel_left,
        mul_assoc, ← map_mul, hb, map_mul, mul_assoc]
    · rw [map_mul, map_mul, map_inv, hδ, hd, mul_one, mul_inv_cancel]
    · rw [map_mul, map_mul, map_inv, hq1, mul_one, mul_inv_cancel]

end Langlands.Endoscopy.Tempered
