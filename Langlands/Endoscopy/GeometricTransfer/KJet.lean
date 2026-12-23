import Langlands.Endoscopy.GeometricTransfer.JetKernel
import Langlands.Endoscopy.GeometricTransfer.KTranspose

/-! # Local test maps and geometric duals in K-space measure coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set Topology
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer

namespace ArchOrbital
universe u v w t

/-- A presentation of a local test quotient by a closed space of coefficients. -/
structure Coefficients (A : ArchOrbital.{u,v,w}) (S : Set A.X) where
  Index : Type t
  read : A.Local S →L[ℂ] (Index → ℂ)
  closed : IsClosedEmbedding read

namespace Coefficients
variable {A B : ArchOrbital.{u,v,w}} {S : Set A.X} {R : Set B.X}
  (J : A.Coefficients S)

abbrev model := A.jetModel S J.read J.closed

include J in
/-- The kernel of localization is detected by supported distributions. -/
theorem mem_kernel (x : A.Q) :
    x ∈ A.germKernel S ↔ ∀ d : A.supported S, d.val x = 0 := by
  constructor
  · exact fun hx d => A.mem_supported_iff.mp d.property hx
  · intro h
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change A.localize S x = 0
    apply J.closed.injective
    rw [map_zero]
    funext i
    exact h (A.supportedEquiv S ((ContinuousLinearMap.proj i).comp J.read))

variable {D : Submodule ℂ (A.Q →L[ℂ] ℂ)} (hD : D = A.supported S)
  {M : Type*} [AddCommMonoid M] [Module ℂ M] (c : M ≃ₗ[ℂ] D)

/-- Transport measured distributions through a Haar coordinate and the continuous
local dual identification. -/
abbrev distributions : J.model.Distributions where
  Space := M
  add := Module.addCommMonoidToAddCommGroup ℂ
  coord := (c.trans (LinearEquiv.ofEq D _ hD)).trans (A.supportedEquiv S).symm

theorem eval_distributions (d : M) (x : A.Q) :
    (J.distributions hD c).eval d x = (c d).val x := rfl

variable (J' : B.Coefficients R) (L : A.Q →L[ℂ] B.Q)
  (hL : ∀ d : B.supported R, d.val.comp L ∈ A.supported S)

include J' hL in
theorem maps_kernel : A.germKernel S ≤ (B.germKernel R).comap L.toLinearMap := by
  intro x hx
  exact (J'.mem_kernel (L x)).mpr fun d => A.mem_supported_iff.mp (hL d) hx

/-- A continuous test map whose transpose preserves the prescribed supports descends. -/
def descend : A.Local S →L[ℂ] B.Local R := localMap L (J'.maps_kernel L hL)

theorem descend_apply (x : A.Q) : J'.descend L hL (A.localize S x) = B.localize R (L x) := rfl

end Coefficients
end ArchOrbital

namespace KOrbital
open Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean ArchOrbital
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean
open ArchIntegrals (StableConverges stable stableSpace SI)

variable {K : MW.KSpace} (C : Data K) (O : Set K.points)
  (R : ∀ i, OrbitRepresentatives (K.θ i) (part O i))

include R in
theorem geomOver_eq : geomOver C O = (invariant C).supported (locus O) := by
  let _ := K.family.finite
  apply le_antisymm inf_le_right
  intro d hd
  apply (mem_over C O d).mpr
  intro i
  have h := (Family.supported_iff (fun j => (C j).orbital) measureFrame (locus O) d).mp hd i
  change (dual C d i) ∈ (C i).orbital.geomAt (C i).orbit (overSemisimple (K.θ i) (part O i))
  obtain ⟨s, hs, hr⟩ := (R i).finiteOrbits
  refine ⟨⟨s, hs, (C i).orbital.supported_mono ?_ h⟩, h⟩
  intro x hx
  obtain ⟨y, hy, he⟩ := hr x hx
  exact mem_iUnion₂.mpr ⟨y, hy, he⟩

variable (P : (invariant C).Coefficients (locus O))

/-- Geometric distributions over the specified semisimple locus with the common dual line. -/
abbrev sourceDist : P.model.Distributions :=
  P.distributions (M := ↥(geomOver C O) ⊗[ℂ] DualMes C) (geomOver_eq C O R) (distCoord C ↥(geomOver C O))

variable {H J : GroupScheme (Spec (CommRingCat.of ℝ))}
  {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}
  [IsAffineHom H.X.hom] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  {S : StableData E} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
  {k : StableConverges S W} {T : ∀ p : Regular φ, StableRepresentatives φ p}
  (U : Set (rationalPoints H))
  (Q : (stableSpace S W k T).Coefficients (E.project ⁻¹' overSemisimple θ U))
  (L : I C →L[ℂ] SI S W k T) (hc : ∀ g, Continuous (fun p => stable S W k T p g))
  (A : ∀ i, (C i).supportData (part O i) U (L.comp (inject C i)))
  (dh : Measure (rationalPoints H)) [dh.IsHaarMeasure]

/-- Stable geometric distributions with the dual line downstairs. -/
abbrev stableDist : Q.model.Distributions :=
  Q.distributions (M := ↥(ArchIntegrals.stableOver S W k T U) ⊗[ℂ] HaarLine.DualMes (rationalPoints H))
    (D := ArchIntegrals.stableOver S W k T U) rfl (HaarLine.distCoord dh ↥(ArchIntegrals.stableOver S W k T U))

/-- The test transfer on closed germ quotients, obtained from the support theorem. -/
def jetTransfer : (invariant C).Local (locus O) →L[ℂ]
    (stableSpace S W k T).Local (E.project ⁻¹' overSemisimple θ U) :=
  Q.descend L fun d => (transferOver C O U L hc A d).property.2

theorem jetTransfer_apply (x : I C) :
    jetTransfer C O U Q L hc A ((invariant C).localize (locus O) x) =
    Q.model.loc (L x) := rfl

set_option maxHeartbeats 800000 in
theorem transpose_jetTransfer :
    (sourceDist C O R P).transpose (stableDist U Q dh) (jetTransfer C O U Q L hc A) =
      transferGeom C O U L hc A dh := by
  apply LinearMap.ext
  intro d
  apply (sourceDist C O R P).eval_injective
  have h := (sourceDist C O R P).eval_transpose (stableDist U Q dh) L.toLinearMap
    (jetTransfer C O U Q L hc A) (fun _ => rfl) d
  refine h.trans ?_
  apply LinearMap.ext
  intro x
  change (HaarLine.distCoord dh ↥(ArchIntegrals.stableOver S W k T U) d).val (L x) =
    (distCoord C ↥(geomOver C O) (transferGeom C O U L hc A dh d)).val x
  rw [transferGeom_coord, transferOver_apply]

end KOrbital
end Langlands.Endoscopy.GeometricTransfer
