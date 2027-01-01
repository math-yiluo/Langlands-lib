import Langlands.Endoscopy.SimultaneousTransfer.RegularSimultaneous
import Langlands.Endoscopy.SimultaneousTransfer.CuspidalGluing
import Langlands.Endoscopy.SimultaneousTransfer.LocalImage

/-! # Cuspidal comparison on the domain of elliptic transfer -/
noncomputable section
universe u w z
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.HarmonicAnalysis
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

namespace LocalFamily
variable (Z : LocalFamily.{u,w} F) (R : RowLaws.{u}) (C : Z.Compatible)

/-- The proper coordinate is independent of the choice of an ambient lift. -/
theorem domainTransfer_eq_of_constant {x y : Z.transferDomain}
    (p : Z.Proper) (i : Z.Plus) (hi : Z.label i = some p)
    (he : (Z.sourceLevi p).constant R.toDescentLaws x.val =
      (Z.sourceLevi p).constant R.toDescentLaws y.val) :
    (Z.domainTransfer R C x).val i = (Z.domainTransfer R C y).val i := by
  have h := Z.simultaneous_generic R C (t := Z.domainTransfer R C x)
    (Z.domainTransfer_solves R C x) p i hi
  rw [he] at h
  exact h.unique R.locallyConstant (Z.simultaneous_generic R C (t := Z.domainTransfer R C y)
    (Z.domainTransfer_solves R C y) p i hi)

theorem domainTransfer_zero_of_constant {x : Z.transferDomain}
    (p : Z.Proper) (i : Z.Plus) (hi : Z.label i = some p)
    (he : (Z.sourceLevi p).constant R.toDescentLaws x.val = 0) :
    (Z.domainTransfer R C x).val i = 0 := by
  have h := Z.domainTransfer_eq_of_constant R C (x := x) (y := 0) p i hi
    (he.trans (map_zero _).symm)
  rw [map_zero] at h
  exact h

/-- The cuspidal classes admitting individual elliptic matches. -/
def domainCusp : Submodule ℂ Z.transferDomain :=
  (Z.diagram R.toDescentLaws).cuspidal.comap Z.transferDomain.subtype

/-- The elliptic projection of the linear transfer on its natural domain. -/
def domainProjection : Z.transferDomain →ₗ[ℂ] (Z.diagram R.toDescentLaws).Elliptic :=
  (Z.diagram R.toDescentLaws).projection.comp (Z.domainTransfer R C)

theorem domainProjection_cuspidal {x : Z.transferDomain} (hx : x ∈ Z.domainCusp R) :
    Z.domainProjection R C x ∈ (Z.diagram R.toDescentLaws).cuspidalTarget := by
  have ht := (Z.domainTransfer R C x).property
  apply Submodule.mem_pi.mpr
  intro e _
  refine ⟨⟨(Submodule.mem_iInf _).mpr ?_, (Submodule.mem_iInf _).mpr ?_⟩, ht.1 (Z.top e)⟩
  · intro r
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp (Z.proper e r)
    have hz : (Z.diagram R.toDescentLaws).constant p x.val = 0 :=
      LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp (Submodule.mem_comap.mp hx) p)
    exact LinearMap.mem_ker.mpr ((ht.2.1 e r).trans (Z.domainTransfer_zero_of_constant R C p _ hp hz))
  · exact fun r => LinearMap.mem_ker.mpr (ht.2.2 e r)

theorem domainProjection_row (f : Z.X.tests.Test) (hf : Z.X.tests.classOf f ∈ Z.transferDomain)
    (j : (Z.diagram R.toDescentLaws).Regular (Z.rows R.toDescentLaws)) :
    (Z.diagram R.toDescentLaws).regularEval (Z.rows R.toDescentLaws) j
      (Z.domainProjection R C ⟨_, hf⟩) =
    (Z.diagram R.toDescentLaws).regularRow (Z.rows R.toDescentLaws) j f :=
  (Z.domainTransfer_solves R C ⟨_, hf⟩ j.1 j.2).trans ((Z.main j.1).rows.onClass_apply _ f)

/-- The inverse inclusion uses only the local comparison for cuspidal families. -/
theorem domainCusp_image {Ω : Type z} [TopologicalSpace Ω]
    {π : (Z.diagram R.toDescentLaws).Regular (Z.rows R.toDescentLaws) → Option Ω}
    (h : (Z.diagram R.toDescentLaws).LocalComparison (Z.rows R.toDescentLaws) π) :
    (Z.domainCusp R).map (Z.domainProjection R C) = (Z.diagram R.toDescentLaws).cuspidalTarget := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact Z.domainProjection_cuspidal R C hx
  intro y hy
  obtain ⟨f, hf, hr⟩ := h.exists_matching_test hy
  have hs (e : Z.Ell) : (Z.main e).rows.Solves (Z.X.tests.classOf f) (y e) := by
    intro j
    exact (hr ⟨e, j⟩).symm.trans ((Z.main e).rows.onClass_apply _ f).symm
  have hd : Z.X.tests.classOf f ∈ Z.transferDomain := fun e => ⟨_, hs e⟩
  refine ⟨⟨_, hd⟩, hf, ?_⟩
  funext e
  exact (Z.domainTransfer_solves R C ⟨_, hd⟩ e).unique
    ((Z.main e).determines R.toDescentLaws) (hs e)

/-- Kernel detection on the cuspidal domain needs only elliptic inversion. -/
theorem domainCusp_detect
    (inv : (Z.diagram R.toDescentLaws).EllipticInversion (Z.rows R.toDescentLaws))
    {x : Z.transferDomain} (hx : x ∈ Z.domainCusp R) (hz : Z.domainProjection R C x = 0) : x = 0 := by
  let D := Z.diagram R.toDescentLaws
  let m := Z.rows R.toDescentLaws
  obtain ⟨x, hx'⟩ := x
  obtain ⟨f, rfl⟩ := Z.X.tests.kernel.mkQ_surjective x
  have hr (j : D.Regular m) : D.regularRow m j f = 0 := by
    have he := Z.domainProjection_row R C f hx' j
    exact he.symm.trans ((congrArg (D.regularEval m j) hz).trans
      (map_zero ((D.stable (D.top j.1)).eval j.2.val)))
  obtain ⟨S, detect, recover⟩ := inv.exists_detecting
  apply Subtype.ext
  apply detect f hx
  intro i hi
  obtain ⟨c, hc⟩ := recover i hi
  rw [hc f, Finsupp.sum]
  exact Finset.sum_eq_zero fun j _ => by rw [hr j, mul_zero]

/-- Cuspidal transfer on its natural domain, without assuming individual
existence at either level. -/
def domainCuspEquiv
    (inv : (Z.diagram R.toDescentLaws).EllipticInversion (Z.rows R.toDescentLaws))
    {Ω : Type z} [TopologicalSpace Ω]
    {π : (Z.diagram R.toDescentLaws).Regular (Z.rows R.toDescentLaws) → Option Ω}
    (h : (Z.diagram R.toDescentLaws).LocalComparison (Z.rows R.toDescentLaws) π) :
    Z.domainCusp R ≃ₗ[ℂ] (Z.diagram R.toDescentLaws).cuspidalTarget := by
  let T := ((Z.domainProjection R C).comp (Z.domainCusp R).subtype).codRestrict
    (Z.diagram R.toDescentLaws).cuspidalTarget (fun x => Z.domainProjection_cuspidal R C x.property)
  apply LinearEquiv.ofBijective T
  constructor
  · intro x y hxy
    apply sub_eq_zero.mp
    apply Subtype.ext
    apply Z.domainCusp_detect R C inv (x - y).property
    change Z.domainProjection R C (x.val - y.val) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg Subtype.val hxy)
  · intro y
    obtain ⟨x, hx, hy⟩ := (show y.val ∈ (Z.domainCusp R).map (Z.domainProjection R C)
      from (Z.domainCusp_image R C h).symm ▸ y.property)
    exact ⟨⟨x, hx⟩, Subtype.ext hy⟩

theorem domainCuspEquiv_apply
    (inv : (Z.diagram R.toDescentLaws).EllipticInversion (Z.rows R.toDescentLaws))
    {Ω : Type z} [TopologicalSpace Ω]
    {π : (Z.diagram R.toDescentLaws).Regular (Z.rows R.toDescentLaws) → Option Ω}
    (h : (Z.diagram R.toDescentLaws).LocalComparison (Z.rows R.toDescentLaws) π)
    (x : Z.domainCusp R) :
    (Z.domainCuspEquiv R C inv h x).val = Z.domainProjection R C x.val := rfl

end LocalFamily
end Langlands.Endoscopy.SimultaneousTransfer
