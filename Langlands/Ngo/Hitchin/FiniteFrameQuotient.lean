import Langlands.GroupScheme.ConstantFiniteSections
import Langlands.GroupScheme.AffineNormalSubgroupQuotientProof
import Langlands.GroupScheme.Commutative.MultiplicativePartQuotient
import Langlands.GroupScheme.FppfQuotientTargetSmooth
import Langlands.GroupScheme.CentralIsogeny.Basic
import Langlands.GroupScheme.SemidirectProduct
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-! # Quotient by a finite subgroup of rational changes of frame -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.ConstantFinite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 350000

namespace Langlands.Ngo.Hitchin.Framing

variable {k : Type u} [Field k] {M : GroupScheme (Spec (.of k))}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
variable (A : Subgroup (Over.mk (𝟙 (Spec (.of k))) ⟶ M.X)) [Finite A]
local notation "D" => group (Spec (CommRingCat.of k)) A

private def inclusion : (D).X ⟶ M.X :=
  Over.homMk (Limits.Sigma.desc (fun a : A => a.val.left)) (by
    apply Limits.Cofan.IsColimit.hom_ext (sectionsColimit _ A)
    intro a
    change Limits.Sigma.ι (fun _ : A => Spec (.of k)) a ≫
      Limits.Sigma.desc (fun b : A => b.val.left) ≫ M.X.hom = _
    rw [Limits.Sigma.ι_comp_desc_assoc, Over.w]
    exact (sectionHom_hom a).symm)

private theorem point_inclusion (T : Over (Spec (.of k))) (a : A) :
    point T a ≫ inclusion A = (Over.homMk T.hom : T ⟶ pt) ≫ a.val := by
  apply Over.OverMorphism.ext
  change (T.hom ≫ Limits.Sigma.ι (fun _ : A => Spec (.of k)) a) ≫
    Limits.Sigma.desc (fun b : A => b.val.left) = T.hom ≫ a.val.left
  rw [Category.assoc, Limits.Sigma.ι_comp_desc]

private lemma const_restrict {T V : Over (Spec (.of k))} (x : T ⟶ (D).X)
    (f : V ⟶ T) (a : A) (h : (labels x).comap f.left.base.hom = LocallyConstant.const _ a) :
    f ≫ x = point V a := by
  exact (congrArg (f ≫ ·) (sectionOf_labels x).symm).trans (comp_sectionOf_of_eq _ f a h)

private lemma inclusion_mul : IsMonHom (inclusion A) := by
  apply Semidirect.isMonHom_of_mul_comp
  intro T x y
  apply hom_ext_of_const (labels x)
  intro V f a ha
  rw [← Category.assoc, MonObj.comp_mul, MonObj.comp_mul, ← Category.assoc,
    ← Category.assoc, const_restrict A x f a ha]
  apply hom_ext_of_const (labels (f ≫ y))
  intro W g b hb
  rw [← Category.assoc, MonObj.comp_mul, MonObj.comp_mul, ← Category.assoc g _ (inclusion A),
    ← Category.assoc g (f ≫ y) (inclusion A), const_restrict A (f ≫ y) g b hb, comp_point, point_mul,
    point_inclusion, point_inclusion, point_inclusion, Subgroup.coe_mul, MonObj.comp_mul]

/-- The homomorphism sending a finite constant label to its rational point. -/
def finiteInclusion : (D) ⟶ M := by
  have := inclusion_mul A
  exact Grp.homMk (inclusion A)

theorem finiteInclusion_point (T : Over (Spec (.of k))) (a : A) :
    point T a ≫ (finiteInclusion A).hom.hom = (Over.homMk T.hom : T ⟶ pt) ≫ a.val :=
  point_inclusion A T a

variable [IsAlgClosed k] [IsAffineHom M.X.hom] [Smooth M.X.hom]

omit [IsAffineHom M.X.hom] in
private theorem mono_inclusion : Mono (inclusion A) := by
  constructor
  intro T x y h
  rw [← sectionOf_labels x, ← sectionOf_labels y]
  apply congrArg
  apply DFunLike.ext
  intro t
  let a := label (x.left t)
  let b := label (y.left t)
  have he (z : T ⟶ (D).X) : (z ≫ inclusion A).left t =
      (label (z.left t)).val.left (IsLocalRing.closedPoint k) := by
    obtain ⟨w, hw⟩ := mem_range_label (z.left t)
    have hz : z.left t = (point pt (label (z.left t))).left (IsLocalRing.closedPoint k) := by
      have hw' : w = IsLocalRing.closedPoint k := Subsingleton.elim _ _
      change z.left t = (𝟙 (Spec (.of k)) ≫ sectionHom _ (label (z.left t))) _
      rw [Category.id_comp, ← hw']
      exact hw.symm
    calc
      _ = (point pt (label (z.left t)) ≫ inclusion A).left (IsLocalRing.closedPoint k) :=
        congrArg (inclusion A).left hz
      _ = _ := by rw [point_inclusion]; rfl
  change a = b
  apply Subtype.ext
  apply Over.OverMorphism.ext
  apply ext_of_apply_closedPoint_eq M.X.hom (Over.w a.val) (Over.w b.val)
  exact (he x).symm.trans ((congrArg (fun e : T ⟶ M.X => e.left t) h).trans (he y))

theorem finiteInclusion_closed : IsClosedSubgroup (finiteInclusion A) := by
  have : Mono (finiteInclusion A).hom.hom := mono_inclusion A
  have : IsFinite ((finiteInclusion A).hom.hom.left ≫ M.X.hom) := by
    rw [Over.w]
    exact group_finite _ A
  exact (IsClosedImmersion.iff_isFinite_and_mono _).mpr
    ⟨IsFinite.of_comp _ M.X.hom, inferInstance⟩

omit [IsAlgClosed k] [IsAffineHom M.X.hom] [Smooth M.X.hom] in
/-- Points in the image are locally rational labels. -/
theorem cover_finiteInclusion {T : Over (Spec (.of k))} (x : T ⟶ (D).X) (U : Sieve T)
    (hu : ∀ (V : Over (Spec (.of k))) (f : V ⟶ T) (a : A),
      f ≫ x ≫ (finiteInclusion A).hom.hom = (Over.homMk V.hom : V ⟶ pt) ≫ a.val → U f) :
    U ∈ Scheme.fppfTopology.over _ T := by
  let d := labels x
  have hm : Sieve.ofArrows _ (fibreHom d) ∈ Scheme.fppfTopology.over _ T := by
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    exact (Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage) _
      (fibreCover d).mem_grothendieckTopology
  apply (Scheme.fppfTopology.over _).superset_covering ?_ hm
  rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  intro a
  apply hu _ _ a
  rw [← Category.assoc, const_restrict A x _ a (comap_fibreHom d a), finiteInclusion_point]

/-- A smooth affine quotient by the finite subgroup of changes of frame. -/
theorem finiteQuotient [IsCommMonObj M.X] :
    ∃ (Q : GroupScheme (Spec (.of k))) (q : M ⟶ Q), IsAffineHom Q.X.hom ∧ Smooth Q.X.hom ∧
      RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (finiteInclusion A)) q := by
  obtain ⟨Q, q, _, ha, hq⟩ := affineNormalSubgroupQuotient k M (D) (finiteInclusion A)
    (finiteInclusion_closed A) (MultiplicativePart.isNormal_of_isCommMonObj _)
  exact ⟨Q, q, ha, hq.smooth_target, hq⟩

end Langlands.Ngo.Hitchin.Framing
