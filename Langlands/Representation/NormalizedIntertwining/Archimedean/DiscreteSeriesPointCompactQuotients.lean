import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointCompactRange
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviGKEquiv

/-!
# Inducing block quotients on compact slices

Surjective maps between the block coefficient spaces give a surjective
compact Levi coefficient map. Compact range lifting then gives a preimage
of each target induced function on compact slices.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean LeviTensor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {π π' : Blocks F B}

private def extendBlockMap
    (q : ∀ i, (π i).gkRep.IntertwiningMap (π' i).gkRep) (i : Fin B.length) :
    (GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ] (GeneralLinear (B.size i) F → ℂ) :=
  extendLinear (π i).KFinite ((π' i).KFinite.subtype ∘ₗ (q i).toLinearMap)

private theorem extendBlockMap_apply
    (q : ∀ i, (π i).gkRep.IntertwiningMap (π' i).gkRep) (i : Fin B.length)
    (v : (π i).KFinite) : extendBlockMap q i v.val = ((q i) v).val :=
  extendLinear_apply _ _ v

private theorem extendBlockMap_translate
    (q : ∀ i, (π i).gkRep.IntertwiningMap (π' i).gkRep) (i : Fin B.length)
    (v : (π i).KFinite) (k : unitaryCompact F (B.size i)) :
    extendBlockMap q i (fun x => v.val (x * k.val)) =
      fun x => extendBlockMap q i v.val (x * k.val) := by
  let u := unitaryCompactMatrix F (B.size i) k
  have hv : ((π i).gkRep u v).val = fun x => v.val (x * k.val) := by
    change Whittaker.rightTranslation ℂ (GeneralLinear (B.size i) F) (Unitary.toUnits u) v.val = _
    rw [show Unitary.toUnits u = k.val from toUnits_unitaryCompactMatrix F (B.size i) k]
    rfl
  rw [← hv, extendBlockMap_apply, extendBlockMap_apply]
  have h := Representation.IntertwiningMap.isIntertwining (π i).gkRep (π' i).gkRep (q i) u v
  rw [h]
  change Whittaker.rightTranslation ℂ (GeneralLinear (B.size i) F)
    (Unitary.toUnits u) ((q i) v).val = _
  rw [show Unitary.toUnits u = k.val from toUnits_unitaryCompactMatrix F (B.size i) k]
  rfl

/-- Tensoring the block maps gives the corresponding compact Levi map. -/
def compactLeviTensorMap
    (q : ∀ i, (π i).gkRep.IntertwiningMap (π' i).gkRep) :
    (compactLeviProductRep π).IntertwiningMap (compactLeviProductRep π') := by
  refine LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    ((tensorOp (extendBlockMap q)).restrict (fun v hv => ?_)) ?_
  · rw [kFiniteLeviProduct_eq_leviSpan] at hv ⊢
    refine tensorOp_mem (fun i w hw => ?_) hv
    rw [extendBlockMap_apply q i ⟨w, hw⟩]
    exact ((q i) ⟨w, hw⟩).property
  · intro k v
    apply Subtype.ext
    change tensorOp (extendBlockMap q) (fun m => v.val (m * k.val)) =
      fun m => tensorOp (extendBlockMap q) v.val (m * k.val)
    refine tensorOp_translate (U := fun i => (π i).KFinite) k.val (fun i w hw => ?_) ?_
    · exact extendBlockMap_translate q i ⟨w, hw⟩
        ⟨k.val i, mem_unitaryCompact_of_mem_leviCompact k.property i⟩
    · exact (kFiniteLeviProduct_eq_leviSpan π).le v.property

theorem compactLeviTensorMap_surjective
    (q : ∀ i, (π i).gkRep.IntertwiningMap (π' i).gkRep) (hq : ∀ i, Function.Surjective (q i)) :
    Function.Surjective (compactLeviTensorMap q) := by
  intro v
  let T := tensorOp (extendBlockMap q)
  have hv := (kFiniteLeviProduct_eq_leviSpan π').le v.property
  have hlift : ∃ w ∈ leviSpan (fun i => (π i).KFinite), T w = v.val := by
    refine leviSpan_induction (p := fun v => ∃ w ∈ leviSpan (fun i => (π i).KFinite), T w = v)
      (fun z hz => ?_) ⟨0, Submodule.zero_mem _, map_zero T⟩ ?_ ?_ hv
    · choose w hw using fun i => hq i ⟨z i, hz i⟩
      refine ⟨prodFun fun i => (w i).val, prodFun_mem_leviSpan fun i => (w i).property, ?_⟩
      change tensorOp (extendBlockMap q) _ = _
      rw [tensorOp_prodFun]
      congr 1
      funext i
      rw [extendBlockMap_apply, hw]
    · rintro a b ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      exact ⟨x + y, Submodule.add_mem _ hx hy, map_add T x y⟩
    · rintro a _ ⟨x, hx, rfl⟩
      exact ⟨a • x, Submodule.smul_mem _ a hx, map_smul T a x⟩
  obtain ⟨w, hw, hEq⟩ := hlift
  exact ⟨⟨w, (kFiniteLeviProduct_eq_leviSpan π).ge hw⟩, Subtype.ext hEq⟩

/-- Surjective block coefficient maps give surjectivity on normalized
induced compact restrictions. -/
def CompactInducedQuotientsFor (F : Type) [RCLike F] : Prop :=
  ∀ (N : ℕ) (B : BlockShape N) (π π' : Blocks F B) (s t : Fin B.length → ℂ)
    (q : ∀ i, (π i).gkRep.IntertwiningMap (π' i).gkRep),
    (∀ i, Function.Surjective (q i)) →
    ∀ f : inducedKFinite π' t, ∃ g : inducedKFinite π s,
      Representation.coindMap (compactLeviInclusion B) (compactLeviTensorMap q)
        (compactRestrictionToCoindV π s g) = compactRestrictionToCoindV π' t f

theorem compactInducedQuotientsFor_of_range (hRange : CompactInducedRangeFor F) :
    CompactInducedQuotientsFor F := by
  intro N B π π' s t q hq f
  exact hRange N B π π' s t (compactLeviTensorMap q) f fun k =>
    compactLeviTensorMap_surjective q hq ((compactRestrictionToCoindV π' t f).val k)

/-- Lifting compact slices of induced block quotients over `ℝ` and `ℂ`. -/
def CompactInducedQuotientsStatement : Prop := CompactInducedQuotientsFor ℝ ∧ CompactInducedQuotientsFor ℂ

theorem compactInducedQuotients : CompactInducedQuotientsStatement :=
  ⟨compactInducedQuotientsFor_of_range compactInducedRange.1,
    compactInducedQuotientsFor_of_range compactInducedRange.2⟩

end Langlands.NormalizedIntertwining.Archimedean
