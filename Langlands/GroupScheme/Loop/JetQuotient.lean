import Langlands.GroupScheme.AffineNormalSubgroupQuotientProof
import Langlands.GroupScheme.DominantHomFaithfullyFlat
import Langlands.GroupScheme.AutomorphicAction.FppfCenterQuotient
import Langlands.GroupScheme.Rational.FppfQuotientSmooth
import Langlands.GroupScheme.FppfQuotientTargetSmooth
import Langlands.GroupScheme.Rational.SplitTorusDominationPower
import Langlands.GroupScheme.Lie.SmoothDifferential

/-! # Smooth quotient by the image of a homomorphism of jet groups -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.GroupScheme.Loop.Jets

variable {K : Type u} [Field K] {G H Q : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom Q.X.hom]

local notation "κ" => CommRingCat.of K

/-- Lift a point of an affine fppf quotient after a single faithfully flat
extension. The extension ring may be taken Noetherian for Noetherian input. -/
theorem lift_ff (q : H ⟶ Q) [Flat q.hom.hom.left] [Surjective q.hom.hom.left]
    [LocallyOfFinitePresentation q.hom.hom.left] (A : CommAlgCat.{u} K) (z : Q.affinePoints A) :
    ∃ (B : CommAlgCat.{u} K) (i : A ⟶ B), i.hom.toRingHom.FaithfullyFlat ∧
      (IsNoetherianRing A → IsNoetherianRing B) ∧
      ∃ y : H.affinePoints B, y ≫ q.hom.hom = Q.affinePointMap i z := by
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have : IsAffine Q.X.left := isAffine_of_isAffineHom Q.X.hom
  have : IsAffineHom q.hom.hom.left := inferInstance
  let T := (algSpec κ).obj (op A)
  have : IsAffine T.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of A)))
  let L := AutomorphicAction.fppfQuotientPointLift q (T := T) z
  have hL : IsAffine L.cover.left := by
    change IsAffine (pullback (show T ⟶ Q.X from z).left q.hom.hom.left)
    infer_instance
  obtain ⟨⟨B⟩, ⟨e⟩⟩ := (essImage_algSpec (G := L.cover)).mpr hL
  have : Flat L.projection.left := L.flat
  have : Surjective L.projection.left := L.surjective
  have : LocallyOfFinitePresentation L.projection.left := L.locallyOfFinitePresentation
  let i : A ⟶ B := (algSpec.fullyFaithful.preimage (e.hom ≫ L.projection)).unop
  have hi : (algSpec κ).map i.op = e.hom ≫ L.projection := algSpec.fullyFaithful.map_preimage _
  have hff : i.hom.toRingHom.FaithfullyFlat := by
    apply (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom i.hom.toRingHom)).mp
    change Flat ((algSpec κ).map i.op).left ∧ Surjective ((algSpec κ).map i.op).left
    rw [hi, Over.comp_left]
    constructor <;> infer_instance
  refine ⟨B, i, hff, ?_, e.hom ≫ L.lift, ?_⟩
  · intro hA
    have : IsLocallyNoetherian T.left :=
      (isLocallyNoetherian_Spec (R := CommRingCat.of A)).mpr hA
    exact (isLocallyNoetherian_Spec (R := CommRingCat.of B)).mp
      (LocallyOfFiniteType.isLocallyNoetherian (e.hom.left ≫ L.projection.left))
  · change (e.hom ≫ L.lift) ≫ q.hom.hom = (algSpec κ).map i.op ≫ z
    rw [hi, Category.assoc, Category.assoc, L.commutes]

/-- A quotient map of finite type jet groups, with a smooth projection and
local lifting to the original source for every point of the kernel. -/
structure QuotientMap (f : G ⟶ H) (Q : GroupScheme (Spec κ)) where
  π : H ⟶ Q
  smooth : Smooth π.hom.hom.left
  surj : Surjective π.hom.hom.left
  kill (A : CommAlgCat.{u} K) (x : G.affinePoints A) :
    (x ≫ f.hom.hom) ≫ π.hom.hom = 1
  lift (A : CommAlgCat.{u} K) (y : H.affinePoints A) : y ≫ π.hom.hom = 1 →
    ∃ (B : CommAlgCat.{u} K) (i : A ⟶ B), i.hom.toRingHom.FaithfullyFlat ∧
      ∃ x : G.affinePoints B, x ≫ f.hom.hom = H.affinePointMap i y

open AffineHomImage in
/-- The image is smooth even if the kernel of `f` is not. -/
theorem exists_quotient [Smooth G.X.hom] [Smooth H.X.hom] [IsCommMonObj H.X] (f : G ⟶ H) :
    ∃ Q : GroupScheme (Spec κ), IsAffineHom Q.X.hom ∧ Smooth Q.X.hom ∧ IsCommMonObj Q.X ∧
      Nonempty (QuotientMap f Q) := by
  obtain ⟨hI, hflat, hsurj, hfp, _⟩ := projection_geometry f
  have hnormal : (SubgroupFunctor.range (AffineHomImage.inclusion f)).IsNormal := by
    intro T g x _ hx
    rw [mul_comm g x, mul_inv_cancel_right]
    exact hx
  obtain ⟨Q, q, _, hQ, hq⟩ := affineNormalSubgroupQuotient K H (image f) (AffineHomImage.inclusion f)
    (inferInstanceAs (IsClosedImmersion (AffineHomImage.inclusion f).hom.hom.left)) hnormal
  have : IsAffine Q.X.left := isAffine_of_isAffineHom Q.X.hom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have : QuasiCompact q.hom.hom.left := inferInstance
  have hs : Smooth q.hom.hom.left := hq.smooth_of_smooth_kernel
    (z := AffineHomImage.inclusion f) ⟨Over.mono_of_mono_left _, rfl⟩ hI
  have hker (A : CommAlgCat.{u} K) (y : H.affinePoints A) :
      y ≫ q.hom.hom = 1 ↔ ∃ z : (image f).affinePoints A, z ≫ (AffineHomImage.inclusion f).hom.hom = y := by
    rw [← mem_range_kernelι_iff, hq.2.2.2, SubgroupFunctor.mem_range]
  refine ⟨Q, hQ, hq.smooth_target, hq.isCommMonObj,
    ⟨⟨q, hs, hq.2.1, fun A x => ?_, fun A y hy => ?_⟩⟩⟩
  · exact (hker _ _).mpr ⟨x ≫ (projection f).hom.hom, by
      rw [Category.assoc, ← Grp.comp_hom_hom, projection_inclusion]⟩
  · obtain ⟨z, hz⟩ := (hker A y).mp hy
    obtain ⟨B, i, hi, _, x, hx⟩ := lift_ff (projection f) A z
    refine ⟨B, i, hi, x, ?_⟩
    rw [← projection_inclusion f, Grp.comp_hom_hom, ← Category.assoc, hx,
      affinePointMap_apply, Category.assoc, hz, affinePointMap_apply]

end Langlands.GroupScheme.Loop.Jets
