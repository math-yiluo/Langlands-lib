import Langlands.Endoscopy.Rigid.Global.NormLimit

/-! # The localized representative and its norm -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois CocharacterData Finsupp

universe u t

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))
  {Y : Type t} [AddCommGroup Y] {C : CocharacterData Gal(AlgebraicClosure F/F) Y}
  {i : Index F} (hi : i.Splits C)

local notation "Γ" => Gal(AlgebraicClosure F/F)

namespace Index

local notation "P" => i.placeSystem ι
local notation "X" => i.PlacesAbove ι

/-- Norm over the local Galois group cut out by a global level. -/
def placeNorm (i : Index F) (C : CocharacterData Γ Y) (v : Place F) : Y →ₗ[ℤ] Y :=
  ∑ q : (i.atPlace ι v).Quot, C.act (decomp ι v (Quotient.out q))

theorem placeNorm_apply (v : Place F) (y : Y) :
    placeNorm ι i C v y =
      ∑ q : (i.atPlace ι v).Quot, C.act (decomp ι v (Quotient.out q)) y :=
  LinearMap.sum_apply _ _ _

include hi in
theorem divisorNorm_single_dot (v : ↥i.places) (y : Y) :
    (divisorNorm ι i C (single ((P).dot v) y)) ((P).dot v) = placeNorm ι i C v.val y := by
  classical
  rw [divisorNorm_apply, Finsupp.finsetSum_apply, placeNorm_apply]
  symm
  refine Fintype.sum_of_injective (i.incl ι v.val) (i.incl_injective ι v.val) _ _ ?_ ?_
  · intro q hq
    rw [translate_single]
    apply single_eq_of_ne
    intro h
    apply hq
    have hh := (i.placeSystem_stabilizer ι v _).mp h.symm
    rw [show i.quotient (Quotient.out q) = q from Quotient.out_eq _] at hh
    exact hh
  · intro q
    have he : i.quotient (Quotient.out (i.incl ι v.val q)) =
        i.quotient (decomp ι v.val (Quotient.out q)) := by
      exact (Quotient.out_eq _).trans (congrArg (i.incl ι v.val) (Quotient.out_eq q)).symm
    rw [hi.translate_eq he, translate_single, placeSystem_decomp, single_eq_same]

open scoped Classical in
/-- Transport coefficients into the chosen position before taking the
local augmentation quotient. -/
def transported (C : CocharacterData Γ Y) (v : ↥i.places)
    (r : Transporters Γ ((P).dot v)) : (X →₀ Y) →ₗ[ℤ] Y :=
  lsum ℤ fun x => if ∃ σ : Γ, σ • x = (P).dot v then C.act (r.toGroup x) else 0

theorem mk_transported (v : ↥i.places) (r : Transporters Γ ((P).dot v)) (f : X →₀ Y)
    (hf : f ∈ C.numerator (P).chosen) :
    (C.augmentationAt ((P).dot v)).mkQ (transported ι C v r f) =
      C.localize (P).chosen r (C.divisorClass (P).chosen f hf) := by
  classical
  change (C.augmentationAt ((P).dot v)).mkQ (transported ι C v r f) =
    lsum ℤ (C.term r) f
  have he : ∑ x ∈ f.support, single x (f x) = f := f.sum_single
  rw [← he, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : ∃ σ : Γ, σ • x = (P).dot v <;>
    simp only [transported, lsum_single, term, hx, ite_true, ite_false,
      LinearMap.comp_apply, LinearMap.zero_apply, map_zero]

include hi in
theorem divisorNorm_at_dot_single (v : ↥i.places) (r : Transporters Γ ((P).dot v))
    (x : X) (y : Y) :
    divisorNorm ι i C (single x y) ((P).dot v) =
      placeNorm ι i C v.val (transported ι C v r (single x y)) := by
  classical
  rw [transported, lsum_single]
  split
  · rename_i h
    rw [← hi.norm_translate (r.toGroup x), translate_single, r.hit x h,
      divisorNorm_single_dot ι hi]
  · rename_i h
    rw [LinearMap.zero_apply, map_zero, divisorNorm_apply, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun q _ => by
      rw [translate_single]
      exact single_eq_of_ne (fun he => h ⟨_, he.symm⟩)

include hi in
theorem divisorNorm_at_dot (v : ↥i.places) (r : Transporters Γ ((P).dot v)) (f : X →₀ Y) :
    divisorNorm ι i C f ((P).dot v) = placeNorm ι i C v.val (transported ι C v r f) := by
  have he : ∑ x ∈ f.support, single x (f x) = f := f.sum_single
  rw [← he, map_sum, map_sum, map_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun x _ => divisorNorm_at_dot_single ι hi v r x (f x)

theorem exists_local_representative (v : ↥i.places)
    {x : C.plus (P).chosen} (hx : x ∈ LinearMap.ker (classNorm ι hi)) :
    ∃ y, placeNorm ι i C v.val y = 0 ∧
      (C.augmentationAt ((P).dot v)).mkQ y =
        C.localize (P).chosen (Transporters.choose Γ ((P).dot v)) x := by
  rcases x with ⟨_, f, hf, rfl⟩
  let r := Transporters.choose Γ ((P).dot v)
  have hz : divisorNorm ι i C f = 0 := hx
  exact ⟨_, (divisorNorm_at_dot ι hi v r f).symm.trans (DFunLike.congr_fun hz _),
    mk_transported ι v r f hf⟩

theorem exists_absolute_representative (v : Place F)
    {x : C.plus (absoluteSystem ι).chosen} (hx : x ∈ normImage ι hi) :
    ∃ y, placeNorm ι i C v y = 0 ∧
      (C.augmentationAt ((absoluteSystem ι).dot v)).mkQ y =
        C.localize (absoluteSystem ι).chosen (Transporters.choose Γ ((absoluteSystem ι).dot v)) x := by
  obtain ⟨z, hz, rfl⟩ := hx
  let H := (hi.absolute ι).isLift
  by_cases hv : v ∈ i.places
  · let w : ↥i.places := ⟨v, hv⟩
    obtain ⟨y, hy, he⟩ := exists_local_representative ι hi w hz
    refine ⟨y, hy, ?_⟩
    have hh := H.localize_at Subtype.val_injective w (H.dot w)
      (augmentationAt_eq ι hi w) (Transporters.choose _ _) (Transporters.choose _ _) z
    rw [← he] at hh
    exact hh.symm
  · refine ⟨0, map_zero _, ?_⟩
    have hm : v ∉ Set.range (Subtype.val : ↥i.places → Place F) := by
      rintro ⟨w, rfl⟩
      exact hv w.property
    rw [map_zero]
    exact (H.localize_outside hm (Transporters.choose _ _) z).symm

end Index

/-- A single global splitting level supplies norm-zero representatives
of all the localizations, including the infinite places. -/
theorem globalNorm_local_representatives {hc : ∃ i : Index F, i.Splits C}
    (x : globalNorm ι hc) :
    ∃ i : Index F, i.Splits C ∧ ∀ v : Place F, ∃ y, Index.placeNorm ι i C v y = 0 ∧
      (C.augmentationAt ((absoluteSystem ι).dot v)).mkQ y =
        C.localize (absoluteSystem ι).chosen (Transporters.choose Γ ((absoluteSystem ι).dot v)) x.val := by
  obtain ⟨i, h, hx⟩ := x.property
  exact ⟨i, h, fun v => Index.exists_absolute_representative ι h v hx⟩

end Langlands.Endoscopy.Rigid.Global
