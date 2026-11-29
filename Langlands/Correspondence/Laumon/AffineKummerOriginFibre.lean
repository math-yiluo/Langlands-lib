import Langlands.Correspondence.Laumon.AffineKummerPowerCover
import Langlands.Correspondence.Laumon.ArithmeticFourierOriginFibre
import WeilConjectures.AlgebraicGeometry.Morphisms.UniversalHomeomorphism

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k] (n : ℕ)

local notation "Specₖ" => Spec (CommRingCat.of k)
local notation "A" => fourierLine k
local notation "B" => fourierBase k
local notation "j" => fourierPuncturedInclusion k
local notation "i" => fourierOrigin k
local notation "q" => affineLinePower k n

/-- The scheme-theoretic fibre of the affine power map at zero. -/
def affinePowerOriginFibre : Over Specₖ :=
  Over.mk (pullback.snd (q).left (i).left)

local notation "Z" => affinePowerOriginFibre k n

def affinePowerOriginProjection : Z ⟶ B :=
  Over.homMk (Z).hom (Category.comp_id _)

def affinePowerOriginInclusion : Z ⟶ A :=
  Over.homMk (pullback.fst (q).left (i).left) (by
    have h : pullback.fst (q).left (i).left ≫ (q).left ≫ (A).hom =
        pullback.snd (q).left (i).left ≫ (i).left ≫ (A).hom := pullback.condition_assoc _
    rw [(q).w, (i).w] at h
    exact h.trans (Category.comp_id _))

theorem isPullback_affinePowerOrigin :
    IsPullback (affinePowerOriginInclusion k n) (affinePowerOriginProjection k n) q i :=
  IsPullback.of_map (Over.forget Specₖ) (Over.OverMorphism.ext pullback.condition)
    (IsPullback.of_hasPullback (q).left (i).left)

instance : IsClosedImmersion (affinePowerOriginInclusion k n).left := by
  have : IsClosedImmersion (i).left := inferInstanceAs (IsClosedImmersion (affineLine.zero k))
  exact inferInstanceAs (IsClosedImmersion (pullback.fst (q).left (i).left))

variable [NeZero n]

instance : IsFinite (affinePowerOriginFibre k n).hom :=
  inferInstanceAs (IsFinite (pullback.snd (q).left (i).left))

instance : LocallyOfFiniteType (affinePowerOriginFibre k n).hom :=
  inferInstanceAs (LocallyOfFiniteType (pullback.snd (q).left (i).left))

instance : QuasiCompact (affinePowerOriginFibre k n).hom :=
  inferInstanceAs (QuasiCompact (pullback.snd (q).left (i).left))

instance : IsSeparated (affinePowerOriginFibre k n).hom :=
  inferInstanceAs (IsSeparated (pullback.snd (q).left (i).left))

private theorem affinePowerOriginCondition :
    (i).left ≫ (q).left = (𝟙 (B).left) ≫ (i).left :=
  (congrArg Over.Hom.left (affineLinePower_comp_origin k n)).trans (Category.id_comp _).symm

/-- The rational origin gives a section of the fibre over the field. -/
def affinePowerOriginSection : B ⟶ Z :=
  Over.homMk (pullback.lift (i).left (𝟙 (B).left) (affinePowerOriginCondition k n))
    (pullback.lift_snd _ _ _)

theorem affinePowerOriginSection_comp_inclusion :
    affinePowerOriginSection k n ≫ affinePowerOriginInclusion k n = i :=
  Over.OverMorphism.ext (pullback.lift_fst _ _ _)

theorem affinePowerOriginSection_comp_projection :
    affinePowerOriginSection k n ≫ affinePowerOriginProjection k n = 𝟙 B :=
  Over.OverMorphism.ext (pullback.lift_snd _ _ _)

instance : IsClosedImmersion (affinePowerOriginSection k n).left := by
  have : Subsingleton (B).left := inferInstanceAs (Subsingleton Specₖ)
  exact isClosedImmersion_of_comp_eq_id (affinePowerOriginProjection k n).left
    (affinePowerOriginSection k n).left (congrArg Over.Hom.left
      (affinePowerOriginSection_comp_projection k n))

instance : Surjective (affinePowerOriginSection k n).left := by
  let f := affinePowerOriginInclusion k n
  let g := affinePowerOriginProjection k n
  let r := affinePowerOriginSection k n
  refine ⟨fun z ↦ ?_⟩
  have hf : (q).left (f.left z) = (i).left (g.left z) :=
    congrArg (fun a : (Z).left ⟶ (A).left ↦ a z)
      (congrArg Over.Hom.left (isPullback_affinePowerOrigin k n).w)
  have hcompl := isCompl_fourierOrigin_punctured k
  have hz : f.left z ∉ Set.range (j).left.base := by
    rintro ⟨w, hw⟩
    have hq : (j).left ((puncturedLinePower k n).left w) = (q).left ((j).left w) :=
      congrArg (fun a : (fourierPuncturedLine k).left ⟶ (A).left ↦ a w)
        (congrArg Over.Hom.left (puncturedLinePower_comp_inclusion k n))
    exact Set.disjoint_left.1 hcompl.disjoint ⟨g.left z, rfl⟩
      ⟨(puncturedLinePower k n).left w, hq.trans ((congrArg (fun a ↦ (q).left a) hw).trans hf)⟩
  have hZ : f.left z ∈ Set.range (i).left.base := hcompl.eq_compl.symm ▸ hz
  obtain ⟨w, hw⟩ := hZ
  refine ⟨w, f.left.isClosedEmbedding.injective ?_⟩
  exact (congrArg (fun a : (B).left ⟶ (A).left ↦ a w)
    (congrArg Over.Hom.left (affinePowerOriginSection_comp_inclusion k n))).trans hw

/-- Inclusion of the origin into the fibre is a universal homeomorphism. -/
instance : IsUniversalHomeomorphism (affinePowerOriginSection k n).left := inferInstance

end Langlands.Henniart.Laumon
