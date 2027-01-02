import Langlands.Stabilization.Local.WeightedPadic.ApartmentFaceCharts
import Langlands.Stabilization.Local.WeightedPadic.ApartmentFaceFrameProof
import Langlands.Stabilization.Local.WeightedPadic.ApartmentFaceSourceProof
import Langlands.Stabilization.Local.WeightedPadic.ApartmentRadicalsProof
import Langlands.LinearAlgebra.GMFamiliesFaces

/-! # Measured inner charts for every chamber above a face -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe v
namespace ApartmentFaceCharts
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Y N : SourceSpace F} (Q : SourceLevi Y N)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {s : T.toGrp ⟶ Y.G}
  {H : Subgroup (rationalPoints Y.G)} (hH : SemistandardCompact s H)

include hH in
private theorem normalize (A : SchemeParabolic Y N (Q.L.levi ≫ Q.L.incl) Q.L.z) :
    ∃ J : SourceLevi Y N, (∃ f : J.L.P ≅ A.P, f.hom ≫ A.incl = J.L.incl) ∧
      J.L.levi ≫ J.L.incl = Q.L.levi ≫ Q.L.incl ∧ J.L.chart.j = Q.L.chart.j ∧
      J.L.chart.U = A.points ∧ J.L.chart.K = H := by
  let B := A.toCoordinates H hH.maximal.1 hH.maximal.2.1
  have hi : B.chart.i = Q.L.chart.i := by
    ext m
    rw [B.points, Q.L.points, show B.levi ≫ B.incl = Q.L.levi ≫ Q.L.incl from A.inclusion]
  have hj : B.chart.j = Q.L.chart.j := by
    funext m
    rw [B.origin, Q.L.origin, hi]
    rfl
  obtain ⟨J, f, hf, hl, ho, hu, hk⟩ :=
    (sourceChartNormalization Q).1 B A.inclusion hj H hH.maximal.1 (hH.factor B)
  exact ⟨J, ⟨f, hf⟩, hl.trans A.inclusion, ho.trans hj, hu, hk⟩

end ApartmentFaceCharts

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- Extend inner chambers to ambient chambers, and normalize the resulting
inner scheme parabolics at the preimage of the common compact subgroup. -/
theorem apartmentFaceCharts : ApartmentFaceChartsStatement.{v} := by
  intro F _ _ _ _ _ X N P T i t A n k D U C K hK hLevi E _ _ Γ d B hBK hB S hS
  obtain ⟨z, ζ, hz, hpos, hc, _, hf, hsign⟩ := C.projected.face hS
  obtain ⟨Y, L, Q, s, hcomp, hs, ht, hi, hj, hu, hk⟩ :=
    apartmentFaceSource P t C.projected.maximal C.projected.ambient hK ζ hc hf
  have hframe := apartmentFaceFrame C Q _ hs ht hi z ζ hz hj
  dsimp only at hframe
  rw [hpos] at hframe
  obtain ⟨⟨J, _, hJ⟩, hker, c, hcN, hfixed, hcY, hheight⟩ := hframe
  let : DecidableEq (EuclideanSpace ℝ (Fin k)) := fun a b => propDecidable (a = b)
  let a := apartmentCenter t U.f
  let I := ↥(parabolics (leviRoots U.R S) a)
  have hExt (V : I) := union_mem_parabolics C.frame.roots hS V.property
  choose _ ν _ _ hcen _ hauto hν using fun V : I =>
    C.projected.face (parabolics_subset_faces _ _ (hExt V))
  have hsigns (V : I) : RealizesRootSet s U.f V.val (ν V) := by
    intro χ hχ
    have hr : apartmentRoot U.f χ ∈ leviRoots U.R S := (hJ.image _).mpr ⟨χ, hχ, rfl⟩
    have hχ' : χ ∈ relativeRoots i := by
      rw [relativeRoots_centralizer_factor dynamicLie i s _ hi ζ hj] at hχ
      exact hχ.1
    rw [hν V χ hχ', Finset.mem_union, or_iff_right (Finset.mem_filter.mp hr).2.1]
  have hfull := ApartmentChambers.full U
  choose W hW using fun V : I => SchemeParabolic.exists_dynamic Q ht (hcen V) (hauto V)
    (hJ.centralizer hfull (U := V) (hsigns V))
  let H := K.comap (rationalPoints.map (L.L.levi ≫ L.L.incl))
  have hH : SemistandardCompact s H := hLevi ζ _ s hj hi
  choose chart hiso hincl horig hrad hcompact using fun V : I =>
    ApartmentFaceCharts.normalize Q hH (W V)
  have hpoint (V : I) : (chart V).L.chart.i = Q.L.chart.i := by
    ext m
    rw [(chart V).L.points, Q.L.points, hincl]
  obtain ⟨base, _⟩ := hJ.baseRadical hfull hW hsigns
  refine ⟨{
    Y := Y
    outer := L
    outerRadical := hu.trans (apartmentRadicals X.D.reductive C.projected.maximal
      C.projected.image hsign).1
    compact := hk.trans hBK.symm
    base := base
    chart := chart
    composite := ⟨by rw [hincl, hcomp.1], fun m => by rw [horig, hcomp.2]⟩
    inclusions := fun V => (hincl V).trans (hincl base).symm
    origins := fun V => (horig V).trans (horig base).symm
    radical := ?_
    restrict := ?_
    maximal := ?_
    factor := ?_
    covers := ?_
    kernel := ?_
    direction := ?_ }⟩
  · intro V
    have he : L.L.chart.i.toMonoidHom = rationalPoints.map (L.L.levi ≫ L.L.incl) :=
      MonoidHom.ext L.L.points
    have hr := ((apartmentRadicals X.D.reductive C.projected.maximal C.projected.image
      (hν V)).2 hsign Y.D.reductive hs hi hj).1
    rw [union_inter_leviRoots_left V.property] at hr
    rw [hrad, (hW V).points, he]
    exact hr
  · intro V y
    rw [hcompact, hk, L.L.points]
    rfl
  · rw [hcompact]
    exact fun _ hH' hle => hH.maximal.2.2.2 hH' hle
  · intro V g
    rw [hcompact]
    exact hH.factor (chart V).L g
  · intro R hi' _
    obtain ⟨V, f, hf'⟩ := hJ.covers hfull hW hsigns R (hi'.trans (hpoint base))
    obtain ⟨e, he⟩ := hiso V
    exact ⟨V, e.trans f, (Category.assoc e.hom f.hom R.incl).trans
      ((congrArg (e.hom ≫ ·) hf').trans he)⟩
  · intro m
    rw [hB, hpoint]
    exact hker m
  · exact ⟨c, hcN, hfixed, by rw [hpoint]; exact hcY, by rw [hB]; exact hheight⟩

end Langlands.Stabilization.Local.WeightedPadic
