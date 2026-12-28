import Langlands.Endoscopy.Weighted.RelativeClass
import Langlands.Endoscopy.Weighted.RationalRadical
import Langlands.Endoscopy.Weighted.UnitSliceProof

/-! # Equisingular unit slices with the relative determinant normalization -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology MeasureTheory
open Langlands.GroupScheme Langlands.LocalField
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.Endoscopy.Weighted.Unramified
open RelativeBlock

universe u v t s e
variable {A : Tests.{u,v}} {Y : Type s} [TopologicalSpace Y] {p : A.Index → Y}
  {R : Ordinary A} {O : OrbitalSpace A p} (D : LeviSlices.{u,v,s,e} R O)
  {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] [IsAffine G.X.left]
  {θ : G ≅ G} {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
  (P : RationalRadical R.space D.incl θ χ)
  (C : ClassChart θ χ P.coord O.π)

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false

/-- Pass from point specializations to a class chart in Levi coordinates. -/
def RationalRadical.classes (hq : IsQuotientMap O.π) (ss : O.X → O.X)
    (hs : ∀ x, TwistedSemisimple θ (P.coord (ss x)))
    (hcl : ∀ x, P.coord (ss x) ∈ closure {y | ∃ g : rationalPoints G,
      g ∈ (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)) ∧ (rationalTwist θ).conj g (P.coord x) = y})
    (hgeo : ∀ x y, O.π x = O.π y → geometricLevi θ χ (P.coord (ss x)) (P.coord (ss y))) :
    ClassChart θ χ P.coord O.π :=
  ⟨continuous_subtype_val.comp P.levi.continuous, hq, P.fixes, ss, hs, hcl, hgeo⟩

namespace LeviSlices

/-- Replace the scalar by the absolute square root of the relative determinant. -/
def relative (Δ : Y → F) : LeviSlices.{u,v,s,e} R O :=
  { D with ratio := fun y => (Real.sqrt (residueNormalizedAbsoluteValue F (Δ y)) : ℂ) }

/-- Changing the scalar leaves the two compatible quotient measures unchanged. -/
def OrbitMeasures.relative (H : D.OrbitMeasures) (Δ : Y → F) : (D.relative Δ).OrbitMeasures where
  Z := H.Z
  closed := H.closed
  sub := H.sub
  measG := H.measG
  borelG := H.borelG
  measM := H.measM
  borelM := H.borelM
  dz := H.dz
  dzM := H.dzM
  right := H.right
  rightM := H.rightM
  haar := H.haar
  haarM := H.haarM
  same := H.same
  νG := H.νG
  νM := H.νM
  ambient := H.ambient
  levi := H.levi

/-- For each relevant equisingular orbit use the same distribution and
centralizer measure for its Levi test and the ambient weighted unit. -/
def EquisingularIntegrals : Prop :=
  ∀ x, Equisingular (Dynamic.centralizer χ) (adjointAt θ (P.coord x)) →
    (∀ g : O.G, g • x = x → O.ω g = 1) →
  ∃ (H : D.OrbitMeasures)
    (hZ : H.Z ≤ R.space.centralizer (D.incl x)) (hω : ∀ z : H.Z, D.ω z = 1) (τ : Dist A),
    (∀ f, Integrable (D.leviOrbit H x f) H.νM ∧
      τ (O.test f) = (twistedDiscriminantFactor F (leviAction (C.fixed (C.ss x))) : ℂ) *
        ∫ q, D.leviOrbit H x f q ∂H.νM) ∧
    R.r τ = sqrtDiscriminant θ (P.coord (C.ss x)) *
      ∫ q, twistedIntegrand R.space (D.incl x) H.Z hZ D.ω hω
        (R.coset.indicator fun _ => 1) (fun g => twistedWeight D.Φ D.a (D.height g))
        (fun z g => by simpa using D.invariant ⟨z.val, H.sub z.property⟩ g 1 (one_mem _)) q ∂H.νG

variable [CharZero F]

theorem pointIntegrals_of_equisingular (hG : IsConnectedReductive G) (hθ : FiniteGeometricOuterOrder θ)
    (h : D.EquisingularIntegrals P C) (y : Y) (hy : C.value y ≠ 0) :
    (D.relative C.value).PointIntegrals.{u,v,t,s,e,t} F C.value y := by
  intro x hx hω
  subst y
  obtain ⟨H, hZ, hz, τ, hM, hR⟩ := h x ((C.equisingular x).mpr hy) hω
  rw [C.blocks x hy] at hR
  exact ⟨H.relative D C.value, hZ, hz, _, _, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, leviAction (C.fixed (C.ss x)),
    action (C.fixed (C.ss x)), τ, C.determinant x, C.levi_ne_zero hG hθ x hy, hM, hR⟩

theorem relative_unit [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
    [T2Space R.G] [LocallyCompactSpace R.G] [TopologicalSpace R.X] [T2Space R.X]
    (hG : IsConnectedReductive G) (hθ : FiniteGeometricOuterOrder θ)
    (hB : R.space.IsTopological) (hcont : Continuous D.groupEquiv.symm)
    (hunit : ∀ g, ‖(O.ω g : ℂ)‖ = 1)
    (hiw : ∀ g : R.G, ∃ m ∈ D.M, ∃ n ∈ P.radical, ∃ k ∈ R.measure.K, g = m * n * k)
    (h : D.EquisingularIntegrals P C) (c : Y) (hc : C.value c ≠ 0) :
    (D.relative C.value).UnitData.{u,v,t,e,t,s} F c ∧ (D.relative C.value).AtClass c := by
  obtain ⟨a, ha⟩ := P.contraction hB
  have hiso := P.isolation O.π c fun x hx => (C.equisingular x).mpr (hx.symm ▸ hc)
  refine unitSlice F (D.relative C.value) P.radical a c C.value hB hcont hunit ha hiso hiw
    C.continuous.continuousAt hc ?_
  filter_upwards [C.continuous.continuousAt.eventually_ne hc] with y hy
  exact ⟨rfl, D.pointIntegrals_of_equisingular P C hG hθ h y hy⟩

end LeviSlices
end Langlands.Endoscopy.Weighted.Unramified
