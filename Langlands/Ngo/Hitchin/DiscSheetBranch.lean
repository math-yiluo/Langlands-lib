import Langlands.Ngo.Hitchin.DiscCentre
import Langlands.Ngo.Hitchin.DiscSheetOrder
import Langlands.Ngo.Hitchin.MovingPointIdeal

/-! # The point ideal on a branch in the pullback cover -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Langlands.GroupScheme
open Scheme.IdealSheafData

namespace Langlands.Ngo.Hitchin.NeutralKernel.Support.Disc

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

variable {k : Type u} [Field k] {B : Type u} [CommRing B]

private lemma maximal_ker (j : Spec (.of k) ⟶ Spec (.of B)) [IsClosedImmersion j] :
    (Ideal.map (Scheme.ΓSpecIso (.of B)).hom.hom
      (j.ker.ideal ⟨⊤, isAffineOpen_top _⟩)).IsMaximal := by
  rw [Scheme.ker_of_isAffine, ideal_top_ofIdealTop]
  apply Ideal.IsMaximal.map_bijective _ (ConcreteCategory.bijective_of_isIso _)
  let u := (Scheme.ΓSpecIso (.of k)).hom
  have hu : Function.Bijective u.hom := ConcreteCategory.bijective_of_isIso _
  rw [← RingHom.ker_comp_of_injective j.appTop.hom hu.1]
  exact RingHom.ker_isMaximal_of_surjective (K := k) _
    (hu.2.comp (IsClosedImmersion.isAffine_surjective_of_isAffine j).2)

private lemma point_ker {Y : Scheme.{u}} {y : Y} (hy : IsClosed {y})
    (a : Spec (.of k) ⟶ Y) (ha : a (IsLocalRing.closedPoint k) = y) :
    a.ker = vanishingIdeal (X := Y) ⟨{y}, hy⟩ := by
  have hr : Set.range a = {y} := Set.range_eq_singleton_iff.mpr fun x =>
    (congrArg a (Subsingleton.elim x _)).trans ha
  rw [← map_bot, ← Scheme.nilradical_eq_bot, ← vanishingIdeal_top, map_vanishingIdeal]
  congr 1
  ext1
  rw [Closeds.coe_closure, Closeds.coe_top, Set.image_univ, hr, hy.closure_eq]
  rfl

variable {X Z : Over (Spec (.of k))} {H : CommGroupScheme X.left}
  {D : Support (X := X) H} {v₀ : D.bad} (d : D.Disc v₀)
  {p : Z ⟶ X} [Algebra (PowerSeries k) B] (m : d.branchTest B ⟶ Over.mk p.left)

local notation "O" => PowerSeries k
local notation "cc" => Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := k)))

/-- A lift of the branch as a morphism to the pullback of the cover to the disc. -/
def branchInclusion : Spec (.of B) ⟶ pullback d.p p.left :=
  pullback.lift (Spec.algebraMap O B) m.left (Over.w m).symm

private lemma base_cartesian : IsPullback cc (𝟙 _) d.p (cc ≫ d.p) := by
  have : IsIso (family X (Over.mk (𝟙 (Spec (.of k))))).hom :=
    inferInstanceAs (IsIso (pullback.snd (𝟙 _) X.hom))
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span {(PowerSeries.X : O) ^ 2}))) ≫ d.p) := by
    dsimp only [p, FormalDisc.toCurve]
    rw [← Category.assoc]
    have := d.d.isClosedImmersion 2
    infer_instance
  exact FormalDisc.centre_cartesian d.p

private lemma centre_map (j : Spec (.of k) ⟶ Spec (.of B))
    (hj : j ≫ Spec.algebraMap O B = cc) : (j ≫ m.left) ≫ p.left = cc ≫ d.p := by
  rw [Category.assoc, show m.left ≫ p.left = Spec.algebraMap O B ≫ d.p from Over.w m,
    ← Category.assoc, hj]

/-- A monomorphism into the pullback cover gives the same reduced fibre over
the marked point on the branch. -/
theorem branch_cartesian [Mono (d.branchInclusion m)] (j : Spec (.of k) ⟶ Spec (.of B))
    (hj : j ≫ Spec.algebraMap O B = cc) : IsPullback j (𝟙 _) m.left (j ≫ m.left) := by
  have h1 : IsPullback (j ≫ d.branchInclusion m) (𝟙 _) (pullback.snd d.p p.left)
      (j ≫ m.left) := by
    apply IsPullback.of_right _ _ (IsPullback.of_hasPullback d.p p.left)
    · rw [Category.assoc, branchInclusion, pullback.lift_fst, hj, d.centre_map m j hj]
      exact d.base_cartesian
    · rw [Category.id_comp, Category.assoc, branchInclusion, pullback.lift_snd]
  have h2 : IsPullback j (𝟙 _) (d.branchInclusion m) (j ≫ d.branchInclusion m) :=
    IsPullback.of_vert_isIso_mono ⟨by rw [Category.id_comp]⟩
  have h := h2.paste_vert h1
  rw [Category.id_comp, branchInclusion, pullback.lift_snd] at h
  exact h

/-- The ideal of the reduced mark pulls back to the maximal ideal of the
chosen closed point on the affine branch. -/
theorem branchIdeal_maximal [IsSeparated p.left] [Mono (d.branchInclusion m)]
    (j : Spec (.of k) ⟶ Spec (.of B)) [IsClosedImmersion j]
    (hj : j ≫ Spec.algebraMap O B = cc) {y : Z.left} (hy : IsClosed {y})
    (ha : (j ≫ m.left) (IsLocalRing.closedPoint k) = y) :
    (branchIdeal y hy m.left).IsMaximal := by
  have : IsClosedImmersion ((j ≫ m.left) ≫ p.left) := by
    rw [d.centre_map m j hj]
    have he : (family X (Over.mk (𝟙 (Spec (.of k))))).hom ≫ X.hom =
        projection X (Over.mk (𝟙 (Spec (.of k)))) := by
      change pullback.snd (𝟙 _) X.hom ≫ X.hom = pullback.fst _ _
      rw [← pullback.condition, Category.comp_id]
    apply isClosedImmersion_of_comp_eq_id X.hom
    rw [Disc.p, FormalDisc.toCurve, Category.assoc, Category.assoc, he, d.d.over,
      ← Spec.map_comp, ← Spec.map_id]
    congr 1
  have : IsClosedImmersion (j ≫ m.left) := IsClosedImmersion.of_comp _ p.left
  rw [branchIdeal, ← point_ker hy _ ha, Multidegree.ker_comap (d.branch_cartesian m j hj).flip]
  exact maximal_ker j

end Langlands.Ngo.Hitchin.NeutralKernel.Support.Disc
