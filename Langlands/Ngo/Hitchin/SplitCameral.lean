import Langlands.Ngo.Hitchin.Cameral
import Langlands.Ngo.Hitchin.Normalization
import Langlands.AlgebraicGeometry.SmoothReducedBase
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! # Restricting parameters and splitting the cameral curve

Ngô, §§4.5, 4.10 and 5.4.2. Pull the cameral curve back along the
splitting cover of the outer form.
-/

noncomputable section
universe u

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open Langlands.AlgebraicGeometry

namespace Langlands.Ngo.Hitchin

variable {B : Scheme.{u}} (X : Over B) {S S' : Over B} {T C : Over X.left}

section Restriction
variable [Smooth X.hom] (rs : C.left.Opens) (a : Parameter X C S) (f : S' ⟶ S)

/-- A parameter whose restriction along `f` meets the regular semisimple
open on every fibre determines a morphism into the generic open. -/
def liftGenericallyRegular
    (h : genericallyRegular X rs ((Over.pullback X.hom).map f ≫ a) = ⊤) :
    S'.left ⟶ (genericallyRegular X rs a).toScheme := by
  refine IsOpenImmersion.lift (genericallyRegular X rs a).ι f.left ?_
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨x, rfl⟩
  change x ∈ f.left ⁻¹ᵁ genericallyRegular X rs a
  rw [← genericallyRegular_pullback, h]
  exact trivial

@[reassoc (attr := simp)]
theorem liftGenericallyRegular_ι
    (h : genericallyRegular X rs ((Over.pullback X.hom).map f ≫ a) = ⊤) :
    liftGenericallyRegular X rs a f h ≫ (genericallyRegular X rs a).ι = f.left :=
  IsOpenImmersion.lift_fac _ _ _

theorem factors_genericallyRegular_iff :
    (∃! g : S'.left ⟶ (genericallyRegular X rs a).toScheme,
      g ≫ (genericallyRegular X rs a).ι = f.left) ↔
      genericallyRegular X rs ((Over.pullback X.hom).map f ≫ a) = ⊤ := by
  constructor
  · rintro ⟨g, hg, _⟩
    rw [genericallyRegular_pullback, ← hg, Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self]
    rfl
  · intro h
    refine ⟨liftGenericallyRegular X rs a f h, liftGenericallyRegular_ι _ _ _ _ _, ?_⟩
    intro g hg
    rw [← cancel_mono (genericallyRegular X rs a).ι, hg, liftGenericallyRegular_ι]

end Restriction

variable (P : Over X.left) (π : T ⟶ C) (a : Parameter X C S)

/-- The outer splitting cover on the relative curve. -/
abbrev splittingCover (S : Over B) : Over (family X S).left :=
  (Over.pullback (family X S).hom).obj P

/-- The cameral curve times the splitting cover, both over the relative curve. -/
abbrev splitCameralCover : Over (family X S).left :=
  cameralCover X π a ⊗ splittingCover X P S

/-- Projection to the original cameral curve. -/
abbrev splitCameralFst : (splitCameralCover X P π a).left ⟶ (cameralCover X π a).left :=
  Limits.pullback.fst (cameralCover X π a).hom (splittingCover X P S).hom

/-- Projection to the splitting cover. -/
abbrev splitCameralSnd : (splitCameralCover X P π a).left ⟶ (splittingCover X P S).left :=
  Limits.pullback.snd (cameralCover X π a).hom (splittingCover X P S).hom

theorem splitCameral_isPullback :
    IsPullback (splitCameralFst X P π a) (splitCameralSnd X P π a)
      (cameralCover X π a).hom (splittingCover X P S).hom :=
  IsPullback.of_hasPullback _ _

instance splitCameralFst_etale [Etale P.hom] : Etale (splitCameralFst X P π a) := by
  have : Etale (splittingCover X P S).hom :=
    inferInstanceAs (Etale (Limits.pullback.snd P.hom (family X S).hom))
  unfold splitCameralFst
  infer_instance

instance splitCameral_reduced [Etale P.hom] [IsReduced (cameralCover X π a).left] :
    IsReduced (splitCameralCover X P π a).left :=
  SmoothReducedBase.isReduced_of_smooth_of_isReduced (splitCameralFst X P π a)

instance splitCameral_finite [IsFinite P.hom] [IsFinite π.left] :
    IsFinite (splitCameralCover X P π a).hom := by
  have : IsFinite (splittingCover X P S).hom :=
    inferInstanceAs (IsFinite (Limits.pullback.snd P.hom (family X S).hom))
  change IsFinite (splitCameralFst X P π a ≫ (cameralCover X π a).hom)
  unfold splitCameralFst
  infer_instance

instance splitCameral_flat [Flat P.hom] [Flat π.left] :
    Flat (splitCameralCover X P π a).hom := by
  have : Flat (splittingCover X P S).hom :=
    inferInstanceAs (Flat (Limits.pullback.snd P.hom (family X S).hom))
  change Flat (splitCameralFst X P π a ≫ (cameralCover X π a).hom)
  unfold splitCameralFst
  infer_instance

/-- Normalize the split cover at a field-valued parameter. -/
def splitCameralNormalization {k : Type u} [Field k] [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsFinite P.hom] [IsFinite π.left]
    (t : Spec (CommRingCat.of k) ⟶ B) (b : Parameter X C (Over.mk t))
    [IsReduced (splitCameralCover X P π b).left] :
    {N : Over (splitCameralCover X P π b).left // IsCurveNormalization N.hom} :=
  normalization ((splitCameralCover X P π b).hom ≫ Limits.pullback.fst t X.hom)

end Langlands.Ngo.Hitchin
