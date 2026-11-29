import Langlands.GroupScheme.AntiAffineQuotientExistenceProof
import Langlands.GroupScheme.CentralIsogeny.FiniteKernelQuotient
import Langlands.GroupScheme.FieldSeparatedProof

/-! # Affineness from separation of the unit by affine homomorphisms -/

universe u

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry TopologicalSpace
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- A smooth connected field group is affine when homomorphisms to affine
field groups separate each nonidentity rational point from the unit. -/
def AffinenessFromPointSeparationStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (G : GroupScheme (Spec (CommRingCat.of k))),
    Smooth G.X.hom → ConnectedSpace G.X.left →
    (∀ g : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X, g ≠ 1 →
      ∃ (A : GroupScheme (Spec (CommRingCat.of k))) (f : G ⟶ A),
        IsAffine A.X.left ∧ g ≫ f.hom.hom ≠ 1) →
    IsAffineHom G.X.hom

/-- The smooth anti-affine kernel of the affinization has only the unit as a
closed point under the separation hypothesis, so it is finite. -/
theorem affinenessFromPointSeparation : AffinenessFromPointSeparationStatement.{u} := by
  classical
  intro k _ _ G hsm hconn hsep
  obtain ⟨D⟩ := antiAffineQuotientExistence k G hsm hconn
  let K := kernel D.projection
  let j := kernelι D.projection
  have : IsAffine D.group.X.left := D.isAffinization.isAffine
  have : Smooth K.X.hom := D.smooth_kernel
  have : IsReduced K.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _ K.X.hom
  have : JacobsonSpace K.X.left := LocallyOfFiniteType.jacobsonSpace K.X.hom
  have hone (a : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ K.X) : a = 1 := by
    by_contra hne
    have hne' : a ≫ j.hom.hom ≠ 1 := by
      intro hz
      apply hne
      apply (cancel_mono j.hom.hom).mp
      rw [hz, MonObj.one_comp]
    obtain ⟨A, f, hA, hf⟩ := hsep (a ≫ j.hom.hom) hne'
    let : IsAffine A.X.left := hA
    have hz : j ≫ f = 0 := D.antiAffine_kernel.hom_eq_zero _
    apply hf
    rw [Category.assoc, ← Grp.comp_hom_hom, hz]
    exact MonObj.comp_one a
  have hclosed (x : K.X.left) (hx : IsClosed ({x} : Set K.X.left)) :
      x ∈ Set.range η[K.X].left := by
    let a : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ K.X :=
      Over.homMk (pointOfClosedPoint K.X.hom x hx) (by simp)
    let y : (Spec (CommRingCat.of k) : Scheme.{u}) := IsLocalRing.closedPoint k
    refine ⟨y, ?_⟩
    calc
      η[K.X].left y = pointOfClosedPoint K.X.hom x hx y :=
        (congrArg (fun b => b.left y) (hone a)).symm
      _ = x := pointOfClosedPoint_apply K.X.hom x hx y
  have : IsClosedImmersion η[K.X].left := unit_isClosedImmersion_of_subsingleton K
  have : Surjective η[K.X].left := by
    constructor
    intro x
    by_contra hx
    obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints
      (show (Set.range η[K.X].left)ᶜ.Nonempty from ⟨x, hx⟩)
      η[K.X].left.isClosedEmbedding.isClosed_range.isOpen_compl.isLocallyClosed
    exact hz (hclosed z hzc)
  have : IsIso η[K.X].left := isIso_of_isClosedImmersion_of_surjective _
  have : IsIso K.X.hom := isIso_of_hom_comp_eq_id η[K.X].left η[K.X].w
  have : IsFinite (kernel D.projection).X.hom := inferInstanceAs (IsFinite K.X.hom)
  have : Smooth D.projection.hom.hom.left := D.smooth_projection
  have : Surjective D.projection.hom.hom.left := D.surjective_projection
  have : QuasiCompact D.projection.hom.hom.left := D.quasiCompact_projection
  have : IsFinite D.projection.hom.hom.left := isFinite_of_finite_kernel D.projection
  rw [← Over.w D.projection.hom.hom]
  infer_instance

end Langlands.GroupScheme
