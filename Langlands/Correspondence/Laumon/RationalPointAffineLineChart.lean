import Langlands.Correspondence.Laumon.RelativeAffineLine
import Langlands.Correspondence.Laumon.SectionAffineLineChart
import WeilConjectures.TraceFormula.InvariantOpenPiece
import WeilConjectures.Mathlib.AlgebraicGeometry.Restrict

/-!
# Affine-line coordinates at a rational point

An affine chart for the section of a smooth curve given by a rational
point gives an étale map to the affine line with that point as its zero fibre.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Henniart.Laumon

open Scheme

variable {k : Type u} [Field k] {S : Over (Spec (.of k))}

/-- The factorization of a morphism through an open containing its range gives a
cartesian square with the identity on the source. -/
theorem isPullback_opensOverLift_id (U : S.left.Opens) {B : Over (Spec (.of k))}
    (a : B ⟶ S) (h : Set.range a.left.base ⊆ U) :
    IsPullback (𝟙 B) (opensOverLift U a h) a (opensOverι U) := by
  have : Mono (opensOverι U) := (Over.forget (Spec (.of k))).mono_of_mono_map
    (show Mono U.ι by infer_instance)
  exact IsPullback.of_horiz_isIso_mono ⟨by rw [Category.id_comp, opensOverLift_ι]⟩

/-- A rational point of a smooth curve is cut out on an affine neighbourhood by an
étale coordinate to the affine line over the field. -/
theorem exists_rationalPoint_affineLineChart [SmoothOfRelativeDimension 1 S.hom]
    (x : RationalPoint S) :
    ∃ (U : S.left.affineOpens) (_ : x.left (IsLocalRing.closedPoint k) ∈ U.1)
      (t : opensOver U.1 ⟶ relativeAffineLine (point k)) (xU : RationalPoint (opensOver U.1)),
      Etale t.left ∧ xU ≫ opensOverι U.1 = x ∧
        IsPullback (𝟙 (point k)) xU (relativeLineZero (point k)) t := by
  obtain ⟨U, hxU, t, _, hEt, ht, s⟩ :=
    exists_affineLine_chart_of_section S.hom x.left (Over.w x) (𝟙 (Spec (.of k)))
      (IsLocalRing.closedPoint k)
  let tU : opensOver U.1 ⟶ relativeAffineLine (point k) := Over.homMk t ht
  let I := x.left ⁻¹ᵁ U.1
  have : Subsingleton (point k).left := inferInstanceAs (Subsingleton (Spec (.of k)))
  have hI : I = ⊤ := by
    ext z
    rw [Subsingleton.elim z (IsLocalRing.closedPoint k)]
    exact ⟨fun _ ↦ trivial, fun _ ↦ hxU⟩
  let e := opensOverι I
  have : IsIso e := by
    have : IsIso ((Over.forget (Spec (.of k))).map e) := Opens.isIso_ι_of_eq_top hI
    exact isIso_of_reflects_iso _ (Over.forget (Spec (.of k)))
  let xU := inv e ≫ opensOverRestrict x U.1
  have he : xU ≫ opensOverι U.1 = x := by
    rw [Category.assoc, (isPullback_opensOverRestrict x U.1).w, ← Category.assoc,
      IsIso.inv_hom_id, Category.id_comp]
  refine ⟨U, hxU, tU, xU, hEt (by infer_instance), he, ?_⟩
  have su : IsPullback (toPoint (opensOver I)) (opensOverRestrict x U.1)
      (relativeLineZero (point k)) tU := by
    apply IsPullback.of_map_of_faithful (Over.forget (Spec (.of k)))
    change IsPullback (toPoint (opensOver I)).left (x.left ∣_ U.1) _ t
    rw [toPoint_left]
    exact s
  have se : IsPullback (inv e) xU (opensOverRestrict x U.1) (𝟙 (opensOver U.1)) :=
    IsPullback.of_horiz_isIso ⟨(Category.comp_id xU).symm⟩
  have h : inv e ≫ toPoint (opensOver I) = 𝟙 (point k) := toPoint_ext _ _
  simpa only [h, Category.id_comp] using se.paste_horiz su

end Langlands.Henniart.Laumon
