import Langlands.Endoscopy.Rigid.Global.CocharacterSum

/-! # Injectivity of ordinary cocharacter localization with a full decomposition image -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open CocharacterData Finsupp

universe u v w t

variable {Γ : Type u} [Group Γ] {Y : Type t} [AddCommGroup Y]
  {V : Type v} {X : Type w} [MulAction Γ X]
  (P : PlaceSystem Γ V X) (C : CocharacterData Γ Y)

namespace CocharacterData

/-- The stabilizer of `a` realizes the entire image of the action on coefficients. -/
def FullDecomposition (a : X) : Prop :=
  ∀ σ : Γ, ∃ τ : Γ, τ • a = a ∧ C.act τ = C.act σ

variable {C} {a : X}

theorem FullDecomposition.sameFiber (ha : C.FullDecomposition a) (σ : Γ) :
    C.SameFiber a (σ • a) := by
  obtain ⟨τ, ht, he⟩ := ha σ
  refine ⟨σ * τ⁻¹, ?_, by rw [mul_smul, inv_smul_eq_iff.mpr ht.symm]⟩
  rw [map_mul, ← he, ← map_mul, mul_inv_cancel, map_one]

variable (C) (a)

/-- The class of the difference between a single term and the same coefficient at `a`. -/
def differenceAt (x : X) : Y →ₗ[ℤ] ((X →₀ Y) ⧸ C.relations X) :=
  (C.relations X).mkQ.comp (lsingle x - lsingle a)

theorem differenceAt_apply (x : X) (y : Y) :
    C.differenceAt a x y = (C.relations X).mkQ (single x y - single a y) := rfl

variable {C a}

theorem FullDecomposition.differenceAt_smul (ha : C.FullDecomposition a) (σ : Γ)
    (x : X) {y : Y} (hy : y ∈ C.inner) :
    C.differenceAt a (σ • x) (C.act σ y) = C.differenceAt a x y := by
  have hp := C.pair_mem σ x a y hy
  have he := (Submodule.Quotient.mk_eq_zero _).mpr hp
  rw [← Submodule.mkQ_apply, map_sub, delta_apply, delta_apply, map_sub, map_sub,
    ← (ha.sameFiber σ).single_eq (C.stable σ y hy)] at he
  rw [differenceAt_apply, differenceAt_apply, map_sub, map_sub]
  rw [← sub_eq_zero, sub_sub_sub_comm]
  exact he

/-- The single-term difference factors through the corresponding stabilizer quotient. -/
def FullDecomposition.sectionAt (ha : C.FullDecomposition a) (x : X) :
    C.LocalPlus x →ₗ[ℤ] ((X →₀ Y) ⧸ C.relations X) :=
  (C.augmentationAt x).liftQ (C.differenceAt a x) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, y, hσ, hy, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
    simpa only [hσ] using ha.differenceAt_smul σ x hy)

theorem FullDecomposition.sectionAt_term (ha : C.FullDecomposition a) (x : X)
    (r : Transporters Γ (P.dot (P.base x))) {y : Y} (hy : y ∈ C.inner) :
    ha.sectionAt _ (C.term r x y) = C.differenceAt a x y := by
  obtain ⟨σ, hσ⟩ := (P.hits_iff x (P.base x)).mpr rfl
  rw [C.term_of_hit r hσ hy]
  exact (congrArg (fun b => C.differenceAt a b (C.act σ y)) hσ.symm).trans
    (ha.differenceAt_smul σ x hy)

/-- For ordinary coefficients, a place realizing the image of the coefficient
representation suffices for injectivity, even before passing to torsion. -/
theorem FullDecomposition.localize_injective (ha : C.FullDecomposition a)
    (hC : ∀ y, y ∈ C.inner) (x : C.plus P.chosen)
    (hx : ∀ v, C.localize P.chosen (Transporters.choose Γ (P.dot v)) x = 0) : x = 0 := by
  classical
  rcases x with ⟨_, f, hf, rfl⟩
  let S := f.support.image P.base
  let r (v : V) := Transporters.choose Γ (P.dot v)
  have he : ∑ w ∈ f.support, f w = 0 := hf.1
  apply Subtype.ext
  change (C.relations X).mkQ f = 0
  calc
    _ = ∑ w ∈ f.support, C.differenceAt a w (f w) := by
      simp only [differenceAt_apply, ← map_sum, Finset.sum_sub_distrib]
      rw [← Finsupp.single_finsetSum, he, single_zero, sub_zero]
      exact congrArg (C.relations X).mkQ (Finsupp.sum_single f).symm
    _ = ∑ v ∈ S, ha.sectionAt (P.dot v)
        (C.localize P.chosen (r v) (C.divisorClass P.chosen f hf)) := by
      simp only [C.localize_class, map_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [Finset.sum_eq_single_of_mem (P.base w) (Finset.mem_image_of_mem P.base hw)]
      · exact (ha.sectionAt_term P w (r _) (hC _)).symm
      · intro v _ hv
        rw [C.term_of_miss (r v) ((P.hits_iff w v).not.mpr (Ne.symm hv)), map_zero]
    _ = 0 := Finset.sum_eq_zero fun v _ => (congrArg (ha.sectionAt (P.dot v)) (hx v)).trans
      (map_zero _)

theorem FullDecomposition.localizations_injective (ha : C.FullDecomposition a)
    (hC : ∀ y, y ∈ C.inner) : Function.Injective (P.localizations C) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply Subtype.ext
  apply ha.localize_injective P hC x.val
  intro v
  exact congrArg Subtype.val (congrArg (fun z : P.LocalFamily C => z v) hx)

end CocharacterData

end Langlands.Endoscopy.Rigid.Global
