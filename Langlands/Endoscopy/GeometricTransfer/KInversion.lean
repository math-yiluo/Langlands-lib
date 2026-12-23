import Langlands.Endoscopy.GeometricTransfer.KLocalSum
import Langlands.Endoscopy.GeometricTransfer.RayInversion
import Langlands.Endoscopy.GeometricTransfer.JetSplitting
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Infinitesimal inversion and the quotient of real geometric distributions -/

noncomputable section
open Topology
open scoped TensorProduct
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.KDiagram.Fibers
open scoped RealStable

variable {K : MW.KSpace} {C : KOrbital.Data K} {Z : KDiagram C} {s : K.points}
  (F : Z.Fibers s) (L : ∀ e, KOrbital.I C →L[ℂ] (Z.upper e).SI) (H : F.Matching L)

/-- Regular inversion in directions separating the K-space localization.
The target supports are taken upstairs in the auxiliary groups. -/
abbrev Directions :=
  ArchOrbital.Ray.Directions (A := KOrbital.invariant C) (B := fun e => (Z.upper e).orbital)
    (KOrbital.locus (KOrbital.stableClass K s))
    (fun e => (Z.upper e).locus (F.U (Z.top e))) L

variable (P : F.Directions L)
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000

include P in
theorem localTests_injective : Function.Injective (F.localTests L H) :=
  P.injective (F.localTests L H) (fun _ _ => rfl)

include P in
theorem localTests_closedEmbedding : IsClosedEmbedding (F.localTests L H) :=
  F.source.model.closedEmbedding (Z.diagram.ellipticJets F.extended) (F.localTests L H)
    (F.localTests_injective L H P)

variable [Fintype Z.E]

include P in
theorem exists_sum (d : F.sourceDist.Space) :
    ∃ a : ∀ e, (F.extendedDist (Z.top e)).Space, d = ∑ e, F.individual L H e (a e) := by
  obtain ⟨a, ha⟩ := F.transferGeom_surjective L H (F.localTests_injective L H P) d
  exact ⟨a, ha.symm.trans (F.transferGeom_sum L H a)⟩

attribute [local instance] KDiagram.finiteAut
variable (h : F.Compatible) (fil : Z.diagram.JetFiltration F.extended F.irrelevant)
  (cov : Z.diagram.Covered) (image : LinearMap.range (Z.tests L).toLinearMap = Z.diagram.projected)

/-- The localized equations on the elliptic test tuple. -/
abbrev solutions := ⨅ k, LinearMap.ker ((F.restrictions h).equation k).toLinearMap

omit [Fintype Z.E] in
include fil cov image in
theorem localTests_range : LinearMap.range (F.localTests L H).toLinearMap = F.solutions h :=
  fil.local_image cov F.source.model (Z.tests L).toLinearMap image (F.localTests L H)
    (F.tests_commute L H) (F.restrictions h).equation (F.restrictions h).equation_loc

/-- Local transfer is a homeomorphism onto the simultaneous solutions. -/
def localEquiv : F.source.model.Space ≃L[ℂ] F.solutions h :=
  (F.source.model.equivRange (Z.diagram.ellipticJets F.extended) (F.localTests L H)
    (F.localTests_injective L H P)).trans
      (ContinuousLinearEquiv.ofEq _ _ (F.localTests_range L H h fil cov image))

omit [Fintype Z.E] in
theorem localEquiv_apply (x : F.source.model.Space) :
    (F.localEquiv L H P h fil cov image x).val = F.localTests L H x := rfl

/-- Sum of the three types of relations, with their own distribution domains. -/
abbrev relations := ⨆ k, LinearMap.range (F.relation h k)

private def byRelations {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {J : JetModel X} {J' : JetModel Y} (A : J.Distributions) (B : J'.Distributions)
    (T : A.Space →ₗ[ℂ] B.Space) (S : Submodule ℂ A.Space)
    (hk : LinearMap.ker T = S) (hs : Function.Surjective T) : (A.Space ⧸ S) ≃ₗ[ℂ] B.Space :=
  (Submodule.quotEquivOfEq _ _ hk.symm).trans (T.quotKerEquivOfSurjective hs)

/-- The quotient by the relations maps isomorphically to the measured
geometric distributions over the source class. -/
def quotientEquiv :=
  byRelations (Z.diagram.ellipticDist (W := F.extended) F.extendedDist) F.sourceDist
    (F.transferGeom L H) (F.relations h) (F.transferGeom_kernel L H h fil cov image)
    (F.transferGeom_surjective L H (F.localTests_injective L H P))

private def project {X : Type*} [AddCommGroup X] [Module ℂ X] {J : JetModel X}
    (A : J.Distributions) (S : Submodule ℂ A.Space) : A.Space →ₗ[ℂ] A.Space ⧸ S := S.mkQ

/-- Class of a tuple of measured distributions modulo the occurrence relations. -/
def classOf := project (Z.diagram.ellipticDist (W := F.extended) F.extendedDist) (F.relations h)

theorem quotientEquiv_apply (a : ∀ e, (F.extendedDist (Z.top e)).Space) :
    F.quotientEquiv L H P h fil cov image (F.classOf h a) =
      ∑ e, F.individual L H e (a e) :=
  F.transferGeom_sum L H a

end Langlands.Endoscopy.GeometricTransfer.KDiagram.Fibers
