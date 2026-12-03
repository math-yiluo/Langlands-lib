import Langlands.MathlibBase
import WeilConjectures.AlgebraicGeometry.AffineSpace.PuncturedLine
import WeilConjectures.TraceFormula.Specialization.GenericDivisorAffineLine
import WeilConjectures.TraceFormula.Specialization.PointsSupport

/-!
# Coordinates and zero fibres of relative affine lines

The affine line over a scheme over a field is itself a scheme over the
field. The projection and the zero section commute with change of base.
On an affine scheme a single global section cuts out the pullback of the
zero section precisely when it generates the closed immersion's ideal.
-/

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable {k : Type u} [Field k]

local notation "n" => ULift (Fin 1)

/-- The affine line over `S`, viewed as a scheme over the ground field. -/
abbrev relativeAffineLine (S : Over (Spec (.of k))) : Over (Spec (.of k)) :=
  Over.mk ((𝔸(n; S.left) ↘ S.left) ≫ S.hom)

/-- The projection of the affine line. -/
abbrev relativeLineProj (S : Over (Spec (.of k))) : relativeAffineLine S ⟶ S :=
  Over.homMk (𝔸(n; S.left) ↘ S.left)

/-- The zero section of the affine line. -/
abbrev relativeLineZero (S : Over (Spec (.of k))) : S ⟶ relativeAffineLine S :=
  Over.homMk (AffineSpace.zeroSection n S.left) (by simp [relativeAffineLine])

/-- Change of base of affine lines. -/
abbrev relativeLineMap {S T : Over (Spec (.of k))} (f : S ⟶ T) :
    relativeAffineLine S ⟶ relativeAffineLine T :=
  Over.homMk (AffineSpace.map n f.left) (by simp [relativeAffineLine, Over.w f])

@[reassoc (attr := simp)]
lemma relativeLineMap_proj {S T : Over (Spec (.of k))} (f : S ⟶ T) :
    relativeLineMap f ≫ relativeLineProj T = relativeLineProj S ≫ f := by
  ext1
  exact AffineSpace.map_over f.left

@[reassoc (attr := simp)]
lemma relativeLineZero_proj (S : Over (Spec (.of k))) :
    relativeLineZero S ≫ relativeLineProj S = 𝟙 S := by
  ext1
  exact AffineSpace.zeroSection_over n S.left

@[reassoc (attr := simp)]
lemma relativeLineZero_map {S T : Over (Spec (.of k))} (f : S ⟶ T) :
    relativeLineZero S ≫ relativeLineMap f = f ≫ relativeLineZero T := by
  ext1
  exact AffineSpace.zeroSection_comp_map f.left

@[simp]
lemma relativeLineMap_comp {S T V : Over (Spec (.of k))} (f : S ⟶ T) (g : T ⟶ V) :
    relativeLineMap f ≫ relativeLineMap g = relativeLineMap (f ≫ g) := by
  ext1
  exact (AffineSpace.map_comp f.left g.left).symm

@[simp]
lemma relativeLineMap_id (S : Over (Spec (.of k))) :
    relativeLineMap (𝟙 S) = 𝟙 (relativeAffineLine S) := by
  ext1
  exact AffineSpace.map_id S.left

/-- The affine-line projection square is cartesian. -/
lemma isPullback_relativeLineProj {S T : Over (Spec (.of k))} (f : S ⟶ T) :
    IsPullback (relativeLineMap f) (relativeLineProj S) (relativeLineProj T) f :=
  IsPullback.of_map_of_faithful (Over.forget _)
    (AffineSpace.isPullback_map f.left : IsPullback (AffineSpace.map n f.left) _ _ f.left)

/-- The zero section square is cartesian. -/
lemma isPullback_relativeLineZero {S T : Over (Spec (.of k))} (f : S ⟶ T) :
    IsPullback f (relativeLineZero S) (relativeLineZero T) (relativeLineMap f) := by
  have h : IsPullback f (relativeLineZero S ≫ relativeLineProj S)
      (relativeLineZero T ≫ relativeLineProj T) f := by
    simpa only [relativeLineZero_proj] using IsPullback.of_id_snd (f := f)
  exact h.of_bot (relativeLineZero_map f).symm (isPullback_relativeLineProj f)

instance (S : Over (Spec (.of k))) [LocallyOfFiniteType S.hom] :
    LocallyOfFiniteType (relativeAffineLine S).hom := by
  change LocallyOfFiniteType ((𝔸(n; S.left) ↘ S.left) ≫ S.hom)
  infer_instance

instance (S : Over (Spec (.of k))) [QuasiCompact S.hom] :
    QuasiCompact (relativeAffineLine S).hom := by
  change QuasiCompact ((𝔸(n; S.left) ↘ S.left) ≫ S.hom)
  infer_instance

instance (S : Over (Spec (.of k))) [IsSeparated S.hom] :
    IsSeparated (relativeAffineLine S).hom := by
  change IsSeparated ((𝔸(n; S.left) ↘ S.left) ≫ S.hom)
  infer_instance

/-- A function on a scheme determines a map to the affine line over the field. -/
def affineLineFunction (U : Over (Spec (.of k))) (a : Γ(U.left, ⊤)) :
    U ⟶ relativeAffineLine (point k) :=
  Over.homMk (AffineSpace.homOfVector U.hom (fun _ : n ↦ a)) (by
    simp [relativeAffineLine, point])

@[simp]
lemma affineLineFunction_coord (U : Over (Spec (.of k))) (a : Γ(U.left, ⊤)) :
    (affineLineFunction U a).left.appTop (AffineSpace.lineCoord (Spec (.of k))) = a :=
  AffineSpace.homOfVector_appTop_coord _ _ _

lemma affineLine_hom_ext {U : Over (Spec (.of k))}
    {f g : U ⟶ relativeAffineLine (point k)}
    (h : f.left.appTop (AffineSpace.lineCoord (Spec (.of k))) =
      g.left.appTop (AffineSpace.lineCoord (Spec (.of k)))) : f = g := by
  ext1
  refine AffineSpace.hom_ext ?_ fun i ↦ ?_
  · have hf := Over.w f
    have hg := Over.w g
    simpa [relativeAffineLine, point] using hf.trans hg.symm
  · obtain rfl : i = (ULift.up 0 : n) := Subsingleton.elim _ _
    exact h

lemma affineLineFunction_comp {U V : Over (Spec (.of k))} (f : U ⟶ V) (a : Γ(V.left, ⊤)) :
    f ≫ affineLineFunction V a = affineLineFunction U (f.left.appTop a) := by
  apply affineLine_hom_ext
  rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    affineLineFunction_coord, affineLineFunction_coord]

lemma affineLineFunction_zero (U : Over (Spec (.of k))) :
    affineLineFunction U 0 = toPoint U ≫ relativeLineZero (point k) := by
  apply affineLine_hom_ext
  rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, affineLineFunction_coord]
  change (0 : Γ(U.left, ⊤)) = (toPoint U).left.appTop
    ((AffineSpace.zeroSection n (point k).left).appTop
      (AffineSpace.coord (point k).left (ULift.up 0)))
  rw [AffineSpace.zeroSection_appTop_coord, map_zero]

lemma affineLineFunction_eq {U : Over (Spec (.of k))} (f : U ⟶ relativeAffineLine (point k)) :
    affineLineFunction U (f.left.appTop (AffineSpace.lineCoord (Spec (.of k)))) = f :=
  affineLine_hom_ext (affineLineFunction_coord _ _)

set_option backward.isDefEq.respectTransparency false in
/-- On an affine scheme a principal closed subscheme is a cartesian zero fibre. -/
theorem isPullback_affineLineFunction_of_ideal {U B : Over (Spec (.of k))}
    (i : B ⟶ U) [IsAffine U.left] [IsClosedImmersion i.left] (a : Γ(U.left, ⊤))
    (ha : i.left.ker.ideal ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {a}) :
    IsPullback (toPoint B) i (relativeLineZero (point k)) (affineLineFunction U a) := by
  have : IsAffine (relativeAffineLine (point k)).left :=
    inferInstanceAs (IsAffine 𝔸(n; Spec (.of k)))
  have hk : (relativeLineZero (point k)).left.ker.comap (affineLineFunction U a).left =
      i.left.ker := by
    refine IdealSheafData.ext_of_isAffine ?_
    rw [IdealSheafData.ideal_top_comap_of_isAffine]
    change Ideal.map _ ((AffineSpace.zeroSection n (Spec (.of k))).ker.ideal
      ⟨⊤, isAffineOpen_top _⟩) = _
    rw [Scheme.Hom.ideal_top_ker_zeroSection, AffineSpace.range_coord_line, Ideal.map_span,
      Set.image_singleton, ha]
    exact congrArg (fun x : Γ(U.left, ⊤) ↦ Ideal.span {x}) (affineLineFunction_coord U a)
  have hd : (relativeLineZero (point k)).left.ker ≤
      (i.left ≫ (affineLineFunction U a).left).ker :=
    (IdealSheafData.comap_le_ker_iff _ (affineLineFunction U a).left i.left).mp hk.le
  have ht := IsClosedImmersion.lift_fac (relativeLineZero (point k)).left
    (i.left ≫ (affineLineFunction U a).left) hd
  have ht' : IsClosedImmersion.lift (relativeLineZero (point k)).left
      (i.left ≫ (affineLineFunction U a).left) hd = (toPoint B).left := by
    have h0 : (relativeLineZero (point k)).left ≫ (relativeLineProj (point k)).left = 𝟙 _ :=
      congrArg Over.Hom.left (relativeLineZero_proj (point k))
    have h1 : (affineLineFunction U a).left ≫ (relativeLineProj (point k)).left = U.hom :=
      AffineSpace.homOfVector_over _ _
    calc
      _ = IsClosedImmersion.lift (relativeLineZero (point k)).left
            (i.left ≫ (affineLineFunction U a).left) hd ≫
          (relativeLineZero (point k)).left ≫ (relativeLineProj (point k)).left := by
        rw [h0, Category.comp_id]
      _ = (toPoint B).left := by
        rw [← Category.assoc, ht, Category.assoc, h1, toPoint_left]
        exact Over.w i
  rw [ht'] at ht
  apply IsPullback.of_map_of_faithful (Over.forget _)
  exact (isPullback_of_isClosedImmersion i.left (relativeLineZero (point k)).left
    (toPoint B).left (affineLineFunction U a).left ht.symm hk).flip

end AlgebraicGeometry.ProEtale.CondensedRing
