import Langlands.GroupScheme.FiniteOrbitMap
import Langlands.AlgebraicGeometry.Picard.AmpleFiniteAffineOpen
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! # Recovering the self fibre product of an orbit map from its stabilizer -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

open ActionStabilizer

namespace SchemeAction

variable {S : Scheme.{u}} {G : GroupScheme S} {X : Over S} (b : SchemeAction G X)
    (x : Over.mk (𝟙 S) ⟶ X)

/-- The stabilizer pulled back to the given section. -/
abbrev sectionStabilizer := pullback (stabProj b) x

/-- The map from the stabilizer to the acting group. -/
def sectionStabilizerMap : b.sectionStabilizer x ⟶ G.X :=
  pullback.fst (stabProj b) x ≫ stabGroup b

lemma sectionStabilizerMap_fixes {T : Over S} (h : T ⟶ b.sectionStabilizer x) :
    b.act (h ≫ b.sectionStabilizerMap x) (toUnit T ≫ x) = toUnit T ≫ x := by
  have e : toUnit T ≫ x = (h ≫ pullback.fst (stabProj b) x) ≫ stabProj b := by
    rw [Category.assoc, pullback.condition, ← Category.assoc,
      toUnit_unique (h ≫ pullback.snd _ _) (toUnit T)]
  rw [e, sectionStabilizerMap, ← Category.assoc, ← b.naturality, act_stabGroup_stabProj]

lemma sectionStabilizerMap_ext {T : Over S} {g h : T ⟶ b.sectionStabilizer x}
    (he : g ≫ b.sectionStabilizerMap x = h ≫ b.sectionStabilizerMap x) : g = h := by
  have e : g ≫ pullback.snd (stabProj b) x = h ≫ pullback.snd (stabProj b) x :=
    toUnit_unique _ _
  apply pullback.hom_ext _ e
  apply stab_hom_ext b
  · rwa [Category.assoc, Category.assoc]
  · rw [Category.assoc, pullback.condition, ← Category.assoc, e, Category.assoc,
      Category.assoc, pullback.condition]

/-- Equal orbit images give a unique stabilizer element relating the two points. -/
lemma orbitMap_relation :
    IsPullback (fst G.X (b.sectionStabilizer x) *
      (snd G.X (b.sectionStabilizer x) ≫ b.sectionStabilizerMap x))
      (fst G.X (b.sectionStabilizer x)) (b.orbitMap x) (b.orbitMap x) := by
  let D := b.sectionStabilizer x
  let i := b.sectionStabilizerMap x
  have hw : (fst G.X D * (snd G.X D ≫ i)) ≫ b.orbitMap x = fst G.X D ≫ b.orbitMap x := by
    rw [comp_orbitMap, comp_orbitMap, b.act_mul, sectionStabilizerMap_fixes]
  have hfix (s : PullbackCone (b.orbitMap x) (b.orbitMap x)) :
      b.act (s.snd⁻¹ * s.fst) (toUnit s.pt ≫ x) = toUnit s.pt ≫ x := by
    rw [b.act_mul, ← b.comp_orbitMap, s.condition, b.comp_orbitMap,
      ← b.act_mul, inv_mul_cancel, b.act_one]
  let h (s : PullbackCone (b.orbitMap x) (b.orbitMap x)) : s.pt ⟶ D :=
    pullback.lift (stabLift b _ _ (hfix s)) (toUnit s.pt) (stabLift_stabProj _ _ _ _)
  have hi (s) : h s ≫ i = s.snd⁻¹ * s.fst := by
    dsimp only [h, i, sectionStabilizerMap]
    rw [pullback.lift_fst_assoc, stabLift_stabGroup]
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ hw) ?_
  refine PullbackCone.IsLimit.mk hw (fun s => lift s.snd (h s)) ?_ ?_ ?_
  · intro s
    rw [MonObj.comp_mul, lift_fst, lift_snd_assoc, hi, mul_inv_cancel_left]
  · intro s
    exact lift_fst _ _
  · intro s m hm hn
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, hn]
    · rw [lift_snd]
      apply sectionStabilizerMap_ext b x
      rw [MonObj.comp_mul, hn] at hm
      rw [Category.assoc, hi, ← hm, inv_mul_cancel_left]

/-- Over the second factor, the self fibre product is a base change of the stabilizer. -/
lemma finite_second_projection (hx : IsFinite (pullback.snd (stabProj b).left x.left)) :
    IsFinite (pullback.snd (b.orbitMap x).left (b.orbitMap x).left) := by
  have hs : IsFinite (b.sectionStabilizer x).hom := by
    have sq := (IsPullback.of_hasPullback (stabProj b) x).map (Over.forget S)
    change IsPullback (pullback.fst (stabProj b) x).left (pullback.snd (stabProj b) x).left
      (stabProj b).left x.left at sq
    rw [← show (pullback.snd (stabProj b) x).left = (b.sectionStabilizer x).hom from
      congrArg (fun f => f.left) (toUnit_unique _ (toUnit (b.sectionStabilizer x))),
      ← sq.isoPullback_hom_snd]
    infer_instance
  have sq := (b.orbitMap_relation x).map (Over.forget S)
  change IsPullback _ (fst G.X (b.sectionStabilizer x)).left
    (b.orbitMap x).left (b.orbitMap x).left at sq
  have hf : IsFinite (fst G.X (b.sectionStabilizer x)).left := by
    change IsFinite (pullback.fst G.X.hom (b.sectionStabilizer x).hom)
    infer_instance
  rw [← sq.isoPullback_inv_snd]
  infer_instance

end SchemeAction

/-- A proper morphism is finite if the second projection of its self fibre product is finite. -/
lemma finite_of_self_pullback {Y Z : Scheme.{u}} (f : Y ⟶ Z) [IsProper f]
    (h : IsFinite (pullback.snd f f)) : IsFinite f := by
  have : LocallyQuasiFinite f := by
    apply LocallyQuasiFinite.of_finite_preimage_singleton
    intro z
    by_cases hz : ∃ y, f y = z
    · obtain ⟨y, rfl⟩ := hz
      refine (((pullback.snd f f).finite_preimage_singleton y).image (pullback.fst f f)).subset ?_
      intro y' hy'
      obtain ⟨t, ht, ht'⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := f) y' y hy'
      exact ⟨t, ht', ht⟩
    · exact Set.finite_empty.subset (fun y hy => (hz ⟨y, hy⟩).elim)
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

/-- An orbit map with finite stabilizer is finite under the properness and separatedness
hypotheses, so it pulls ample line bundles back to ample line bundles. -/
theorem finiteOrbitMap : FiniteOrbitMapStatement.{u} := by
  intro S G X b x hG hX hx
  have : IsProper ((b.orbitMap x).left ≫ X.hom) := by
    rw [Over.w]
    exact hG
  have : IsProper (b.orbitMap x).left := IsProper.of_comp _ X.hom
  have hf := finite_of_self_pullback _ (b.finite_second_projection x hx)
  exact ⟨hf, fun _ hL => hL.pullback_of_isAffineHom (b.orbitMap x).left⟩

end Langlands.GroupScheme
