import Langlands.Endoscopy.Rigid.Global.LimitLocalization

/-! # The sum of local cocharacter classes

The linear maps in the bottom row of Kaletha, *Global rigid inner forms*,
§3.7, Corollary 3.7.4. The target divides the larger coefficient group by
augmentation differences in the inner group.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open CocharacterData Finsupp

universe u v w t

variable {Γ : Type u} [Group Γ] {Y : Type t} [AddCommGroup Y]
  {V : Type v} {X : Type w} [MulAction Γ X]
  (P : PlaceSystem Γ V X) (C : CocharacterData Γ Y)

namespace CocharacterData

/-- Augmentation of the inner group by the full acting group. -/
def fullAugmentation : Submodule ℤ Y :=
  Submodule.span ℤ {d | ∃ (σ : Γ) (y : Y), y ∈ C.inner ∧ d = C.act σ y - y}

/-- The obstruction group for torsion classes. -/
abbrev Obstruction := ↥(Submodule.torsion ℤ (Y ⧸ C.fullAugmentation))

theorem augmentationAt_le_full (a : X) : C.augmentationAt a ≤ C.fullAugmentation := by
  apply Submodule.span_le.mpr
  rintro _ ⟨σ, y, _, hy, rfl⟩
  exact Submodule.subset_span ⟨σ, y, hy, rfl⟩

/-- Pass from the stabilizer quotient to the full augmentation quotient. -/
def toFull (a : X) : C.LocalPlus a →ₗ[ℤ] (Y ⧸ C.fullAugmentation) :=
  (C.augmentationAt a).mapQ C.fullAugmentation LinearMap.id
    (fun _ h => C.augmentationAt_le_full a h)

@[simp] theorem toFull_mk (a : X) (y : Y) :
    C.toFull a ((C.augmentationAt a).mkQ y) = C.fullAugmentation.mkQ y := rfl

theorem full_mk_act_eq (σ : Γ) {y : Y} (hy : y ∈ C.inner) :
    C.fullAugmentation.mkQ (C.act σ y) = C.fullAugmentation.mkQ y := by
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨σ, y, hy, rfl⟩

end CocharacterData

namespace PlaceSystem

/-- The family of local torsion groups with finite support. -/
abbrev LocalFamily := DirectSum V (fun v => C.LocalTor (P.dot v))

theorem localize_zero_of_not_base (v : V) {f : X →₀ Y} (hf : f ∈ C.numerator P.chosen)
    (hv : ∀ x ∈ f.support, P.base x ≠ v) (r : Transporters Γ (P.dot v)) :
    C.localize P.chosen r (C.divisorClass P.chosen f hf) = 0 := by
  rw [C.localize_class]
  refine Finset.sum_eq_zero fun x hx => C.term_of_miss r ?_ _
  rw [P.hits_iff]
  exact hv x hx

theorem localizeTor_support (x : C.PlusTor P.chosen) :
    ∃ S : Finset V, ∀ v, v ∈ S ∨ C.localizeTor P.chosen (P.dot v) x = 0 := by
  classical
  rcases x with ⟨⟨_, f, hf, rfl⟩, ht⟩
  refine ⟨f.support.image P.base, fun v => or_iff_not_imp_left.mpr fun h => ?_⟩
  exact Subtype.ext (P.localize_zero_of_not_base C v hf
    (fun w hw he => h (Finset.mem_image.mpr ⟨w, hw, he⟩)) (Transporters.choose Γ _))

/-- Collect the localizations in the direct sum over all base places. -/
def localizations : C.PlusTor P.chosen →ₗ[ℤ] P.LocalFamily C where
  toFun x := DFinsupp.mk' (fun v => C.localizeTor P.chosen (P.dot v) x)
    (Trunc.mk ⟨(P.localizeTor_support C x).choose.val, (P.localizeTor_support C x).choose_spec⟩)
  map_add' x y := DirectSum.ext fun v => map_add (C.localizeTor P.chosen (P.dot v)) x y
  map_smul' n x := DirectSum.ext fun v => map_smul (C.localizeTor P.chosen (P.dot v)) n x

@[simp] theorem localizations_apply (x : C.PlusTor P.chosen) (v : V) :
    P.localizations C x v = C.localizeTor P.chosen (P.dot v) x := rfl

open Classical in
/-- Add the projections of the local classes to the full quotient. -/
def sumMap : P.LocalFamily C →ₗ[ℤ] C.Obstruction :=
  DirectSum.toModule ℤ V _ (fun v => onTorsion (C.toFull (P.dot v)))

open Classical in
theorem sumMap_eq (x : P.LocalFamily C) (S : Finset V) (hs : ∀ v ∉ S, x v = 0) :
    (P.sumMap C x).val = ∑ v ∈ S, C.toFull (P.dot v) (x v).val := by
  have he : (∑ v ∈ x.support, DirectSum.lof ℤ V (fun i => C.LocalTor (P.dot i)) v (x v)) = x :=
    DirectSum.sum_support_of x
  have hsub : x.support ⊆ S := by
    intro v hv
    exact Classical.byContradiction fun hn => (DFinsupp.mem_support_iff.mp hv) (hs v hn)
  conv_lhs => rw [← he, map_sum, Submodule.coe_sum]
  refine Eq.trans ?_ (Finset.sum_subset hsub (fun v _ hv => ?_))
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [sumMap, DirectSum.toModule_lof]
    rfl
  · rw [DFinsupp.notMem_support_iff.mp hv, Submodule.coe_zero, map_zero]

theorem toFull_term (x : X) (r : Transporters Γ (P.dot (P.base x)))
    {y : Y} (hy : x ∉ P.chosen → y ∈ C.inner) :
    C.toFull (P.dot (P.base x)) (C.term r x y) = C.fullAugmentation.mkQ y := by
  by_cases hx : x ∈ P.chosen
  · have he : P.dot (P.base x) = x := by
      obtain ⟨v, rfl⟩ := hx
      rw [P.base_dot]
    exact (congrArg (C.toFull (P.dot (P.base x)))
      ((congrArg (fun w => C.term r w y) he.symm).trans (C.term_self r y))).trans
        (C.toFull_mk _ _)
  obtain ⟨σ, hσ⟩ := (P.hits_iff x (P.base x)).mpr rfl
  rw [C.term_of_hit r hσ (hy hx), C.toFull_mk, C.full_mk_act_eq _ (hy hx)]

theorem sumMap_localizations (x : C.PlusTor P.chosen) : P.sumMap C (P.localizations C x) = 0 := by
  classical
  rcases x with ⟨⟨_, f, hf, rfl⟩, ht⟩
  let S := f.support.image P.base
  let r (v : V) := Transporters.choose Γ (P.dot v)
  apply Subtype.ext
  rw [P.sumMap_eq C _ S]
  · change ∑ v ∈ S, C.toFull (P.dot v) (C.localize P.chosen (r v)
      (C.divisorClass P.chosen f hf)) = 0
    simp only [C.localize_class, map_sum]
    rw [Finset.sum_comm]
    have he : ∑ w ∈ f.support, f w = 0 := hf.1
    calc
      _ = ∑ w ∈ f.support, C.fullAugmentation.mkQ (f w) := by
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [Finset.sum_eq_single_of_mem (P.base w) (Finset.mem_image_of_mem P.base hw)]
        · exact P.toFull_term C w (r _) (hf.2 w)
        · intro v _ hv
          rw [C.term_of_miss (r v) ((P.hits_iff w v).not.mpr (Ne.symm hv)), map_zero]
      _ = _ := by rw [← map_sum, he, map_zero]
  · intro v hv
    exact Subtype.ext (P.localize_zero_of_not_base C v hf
      (fun w hw he => hv (Finset.mem_image.mpr ⟨w, hw, he⟩)) (r v))

end PlaceSystem

end Langlands.Endoscopy.Rigid.Global
