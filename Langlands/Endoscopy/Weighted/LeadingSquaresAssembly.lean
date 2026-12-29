import Langlands.Endoscopy.Weighted.LeadingRationalLevi
import Langlands.Endoscopy.Weighted.FacetSpecialCovering
import Langlands.Endoscopy.Weighted.FacetTransporterMul
import Langlands.Endoscopy.Weighted.FacetTransporterRestrict
import Langlands.Endoscopy.Weighted.FacetMaxApartmentLevi

/-! # Paired squares of leading centralizers in maximal split apartments -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie GeometricLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

section Rechart

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

/-- Two successive changes of torus are the change by the product. -/
theorem Chart.rechart_rechart (C : Chart R P) (a b : GeometricLie.Points (SeparableClosure F) C.G) :
    (C.rechart a).rechart b = C.rechart (b * a) := by
  unfold Chart.rechart
  congr 1
  · exact (mul_assoc b a C.g).symm
  · apply LinearEquiv.ext
    intro X
    change adjoint C.G _ b (adjoint C.G _ a (C.expand X)) = adjoint C.G _ (b * a) (C.expand X)
    rw [map_mul, Module.End.mul_apply]

/-- Changing the torus back by the inverse restores the expansion. -/
theorem Chart.rechart_inv_expand (C : Chart R P) (a : GeometricLie.Points (SeparableClosure F) C.G)
    (X : ToralPoint D (SeparableClosure F) × (R → SeparableClosure F)) :
    ((C.rechart a).rechart a⁻¹).expand X = C.expand X := by
  change adjoint C.G _ a⁻¹ (adjoint C.G _ a (C.expand X)) = C.expand X
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

variable {S : Set D.I}

/-- A restriction from a chart changed twice is a restriction from the chart
changed once by the product. -/
theorem Chart.Restricts.rechart_rechart {C : Chart R P} {E : Chart S P} {h : S ⊆ R}
    {j : E.G ⟶ C.G} (a b : GeometricLie.Points (SeparableClosure F) C.G)
    (hj : ((C.rechart a).rechart b).Restricts E h j) : (C.rechart (b * a)).Restricts E h j where
  closed := hj.closed
  torus τ := by
    obtain ⟨c, hc, hχ⟩ := hj.torus τ
    refine ⟨c, ?_, hχ⟩
    rw [hc, Chart.rechart_point, Chart.rechart_point, Chart.rechart_point]
    simp only [mul_inv_rev, mul_assoc]
  expand X z := by
    refine (hj.expand X z).trans ?_
    change adjoint C.G _ b (adjoint C.G _ a (C.expand _)) = adjoint C.G _ (b * a) (C.expand _)
    rw [map_mul, Module.End.mul_apply]

/-- A restriction from a changed chart only depends on the changing point. -/
theorem Chart.Restricts.congr_point {C : Chart R P} {E : Chart S P} {h : S ⊆ R}
    {j : E.G ⟶ C.G} {a b : GeometricLie.Points (SeparableClosure F) C.G} (hab : a = b)
    (hj : (C.rechart a).Restricts E h j) : (C.rechart b).Restricts E h j := by
  subst hab
  exact hj

end Rechart

variable {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
  {v₀ : ToralPoint D ℚ} {d : ℚ}
  {Y : Inherited t S W v₀ e P} {Y' : Inherited t S W v₀ e P'}
  {Z : ToralPoint D (AlgebraicClosure k)}

namespace Inherited

/-- The ambient chart recharted by the composite conjugator restricts to the
recharted centralizer chart. -/
theorem OrbitCharts.left {o : Y.LeadingInput d Z} (Q : OrbitCharts o)
    (g : GeometricLie.Points (SeparableClosure F) Q.L.E.G) :
    (Y.C.rechart ((@id (GeometricLie.Points (SeparableClosure F) Y.M.G) (g ≫ Q.L.j.hom.hom) * o.g) ≫ Y.i.hom.hom)).Restricts
      (Q.H.E.rechart (g ≫ Q.i.hom.hom)) (fun _ h => h.1) Q.H.j := by
  have h0 := Q.H.restricts.rechart (g ≫ Q.i.hom.hom)
  have hsq : Q.i.hom.hom ≫ Q.H.j.hom.hom = Q.L.j.hom.hom ≫ Y.i.hom.hom := by
    have := congrArg (fun f => f.hom.hom) Q.square
    simpa only [Grp.comp_hom_hom] using this
  have h1 := Chart.Restricts.rechart_rechart (C := Y.C) (o.g ≫ Y.i.hom.hom)
    ((g ≫ Q.i.hom.hom) ≫ Q.H.j.hom.hom) h0
  refine Chart.Restricts.congr_point ?_ h1
  rw [MonObj.mul_comp]
  congr 1
  simp only [id, Category.assoc, hsq]

/-- Assemble the paired squares of leading centralizers from maximal split
apartments of the two Levi centralizers. -/
theorem pairedSquares_of_pieces
    (hsub : LeadingSubsystemStatement.{i,x,y,r,u}) (hsub' : LeadingSubsystemStatement.{i,x,y,r,u'})
    (hchart : SubsystemChartStatement.{i,x,y,r,u})
    (hchart' : SubsystemChartStatement.{i,x,y,r,u'})
    (htrans : SubsystemTransportStatement.{i,x,y,r,u})
    (htrans' : SubsystemTransportStatement.{i,x,y,r,u'})
    (hre : FacetRechartStatement.{i,x,y,r,u,u'})
    (hmax : FacetMaxTorusStatement.{i,x,y,r,u,u'})
    (hspec : FacetSpecialStatement.{i,x,y,r,u,u'})
    (hmul : PairedTransportersMulStatement.{i,x,y,r,u,u'})
    (hres : PairedTransportersRestrictStatement.{i,x,y,r,u,u'})
    (hlm : MaxApartmentLeviStatement.{i,x,y,r,u})
    (hlm' : MaxApartmentLeviStatement.{i,x,y,r,u'})
    {N : ℕ} (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (o : Y.LeadingInput d Z) (o' : Y'.LeadingInput d Z)
    (hcov : SpecialCoveringStatement.{i,x,y,r,u}) (hcov' : SpecialCoveringStatement.{i,x,y,r,u'})
    [FiniteDimensional ℝ V] (he : t.Invariant e)
    (hpair : Y.M.PairedTransporters Y'.M o.g o'.g)
    (r : Transport R k) (h₁ : o.orbitChart.Realizes r) (h₂ : o'.orbitChart.Realizes r) :
    Nonempty (PairedSquares o o') := by
  obtain ⟨Q⟩ := o.orbitCharts hsub hchart htrans hp hr h₁
  obtain ⟨Q'⟩ := o'.orbitCharts hsub' hchart' htrans' hp hr h₂
  have hQ := Q.levi
  have hQ' := Q'.levi
  have hQl := Q.rationalLevi
  have hQl' := Q'.rationalLevi
  -- a common transport for the two Levi centralizer charts
  have hlv := Y.levi.rechart o.g
  have hlv' := Y'.levi.rechart o'.g
  obtain ⟨rM, hrM, hm⟩ := htrans h₁ hlv
  obtain ⟨rM', hrM', hm'⟩ := htrans' h₂ hlv'
  obtain rfl := hrM.unique hrM'
  obtain ⟨u₂, hu₂, hL⟩ := htrans hm Q.L.restricts
  obtain ⟨u₂', hu₂', hL'⟩ := htrans' hm' Q'.L.restricts
  obtain rfl := hu₂.unique hu₂'
  -- normalization by the common words
  have hnY : o.orbitChart.NormalizedBy W := Y.words.rechart _
  have hnY' : o'.orbitChart.NormalizedBy W := Y'.words.rechart _
  have hnL : Q.L.E.NormalizedBy W := (hnY.restrict hlv).restrict Q.L.restricts
  have hnL' : Q'.L.E.NormalizedBy W := (hnY'.restrict hlv').restrict Q'.L.restricts
  have hnH : Q.H.E.NormalizedBy W := hnY.restrict Q.H.restricts
  have hnH' : Q'.H.E.NormalizedBy W := hnY'.restrict Q'.H.restricts
  -- maximal split apartments of the Levi centralizers
  obtain ⟨gM, gM', -, hgM, hmaxM, hmaxM', -, -, hinv⟩ := hmax hp hr W u₂ hnL hnL' hL hL'
  -- the composite change of torus in the original Levi
  have hchange : Y.M.PairedTransporters Y'.M (@id (GeometricLie.Points (SeparableClosure F) Y.M.G) (gM ≫ Q.L.j.hom.hom) * o.g)
      (@id (GeometricLie.Points (SeparableClosure F') Y'.M.G) (gM' ≫ Q'.L.j.hom.hom) * o'.g) :=
    hmul hp hr o.g _ o'.g _ hpair
      (hres hp hr Q.L.restricts Q'.L.restricts gM gM' hgM)
  obtain ⟨s, hs, hs', hws⟩ := hre hp hr W t Y.words Y'.words Y.realizes Y'.realizes
    Y.sub Y.i Y'.i Y.levi Y'.levi _ _ hchange
  have hleft := Q.left gM
  have hright := Q'.left gM'
  -- the restricted transport of the new ambient charts
  obtain ⟨u, hsu, hu⟩ := htrans hs hleft
  obtain ⟨u', hsu', hu'⟩ := htrans' hs' hright
  obtain rfl := hsu.unique hsu'
  have hDl := hQ.rechart gM
  have hDl' := hQ'.rechart gM'
  have hmaxC := hlm hDl hQl hmaxM
  have hmaxC' := hlm' hDl' hQl' hmaxM'
  obtain ⟨w₀, hadm, ⟨G₀⟩, ⟨G₀'⟩⟩ :=
    hspec hp hr W u (hnH.rechart _) (hnH'.rechart _) hu hu' hmaxC hmaxC'
  have heu : u.Invariant e := hsu.invariant (he.twist Y.sub hws)
  obtain ⟨par⟩ := Chart.Restricts.localParabolics hcov hp hr hadm.1 hu (hnH.rechart _) hDl hQl G₀
  obtain ⟨par'⟩ :=
    Chart.Restricts.localParabolics hcov' hp hr hadm.1 hu' (hnH'.rechart _) hDl' hQl' G₀'
  have hh := hDl.bijective_eval htrans hu heu
  have hh' := hDl'.bijective_eval htrans' hu' heu
  let D₀ : Inherited u (S ∩ remainingRoots R Z) W w₀ e P :=
    { C := Q.H.E.rechart (gM ≫ Q.i.hom.hom)
      M := Q.L.E.rechart gM
      f := (coordinatesStatement hu).some
      i := Q.i
      realizes := hu
      words := hnH.rechart _
      sub := Set.inter_subset_right
      levi := hDl
      base := G₀
      parabolics := par
      height := hh }
  let D₀' : Inherited u (S ∩ remainingRoots R Z) W w₀ e P' :=
    { C := Q'.H.E.rechart (gM' ≫ Q'.i.hom.hom)
      M := Q'.L.E.rechart gM'
      f := (coordinatesStatement hu').some
      i := Q'.i
      realizes := hu'
      words := hnH'.rechart _
      sub := Set.inter_subset_right
      levi := hDl'
      base := G₀'
      parabolics := par'
      height := hh' }
  have hz : insertRoots Q.L.l (0 : ↥(S ∩ remainingRoots R Z) → SeparableClosure F) = 0 := by
    funext a
    simp [insertRoots]
  have hz' : insertRoots Q'.L.l (0 : ↥(S ∩ remainingRoots R Z) → SeparableClosure F') = 0 := by
    funext a
    simp [insertRoots]
  let L : LeadingSquare o D₀ :=
    { j := Q.H.j
      i := Q.L.j
      square := Q.square
      ambient_closed := Q.H.restricts.closed
      levi_closed := Q.L.restricts.closed
      ambient := Q.H.rep
      levi := Q.L.rep
      h := gM⁻¹
      torus := fun X => by
        change Lie.targetMapLinear Q.L.j _ (((Q.L.E.rechart gM).rechart gM⁻¹).expand (X, 0)) = _
        rw [Chart.rechart_inv_expand, Q.L.restricts.expand, hz]
      y := Q.L.y
      residual := Q.L.residual }
  let L' : LeadingSquare o' D₀' :=
    { j := Q'.H.j
      i := Q'.L.j
      square := Q'.square
      ambient_closed := Q'.H.restricts.closed
      levi_closed := Q'.L.restricts.closed
      ambient := Q'.H.rep
      levi := Q'.L.rep
      h := gM'⁻¹
      torus := fun X => by
        change Lie.targetMapLinear Q'.L.j _ (((Q'.L.E.rechart gM').rechart gM'⁻¹).expand (X, 0)) = _
        rw [Chart.rechart_inv_expand, Q'.L.restricts.expand, hz']
      y := Q'.L.y
      residual := Q'.L.residual }
  exact ⟨{
    u := u
    w₀ := w₀
    admissible := hadm
    D₀ := D₀
    D₀' := D₀'
    L := L
    L' := L'
    paired := hinv
    s := s
    g := _
    g' := _
    change := hchange
    realizes := hs
    realizes' := hs'
    weyl := hws
    restricts := hsu
    left := hleft
    right := hright }⟩

end Inherited

/-- Compatible leading centralizers from the auxiliary statements on charts,
transporters, special points and leading subsystems. -/
theorem leadingCentralizer_of_pieces
    (hre : FacetRechartStatement.{i,x,y,r,u,u'})
    (hsub : LeadingSubsystemStatement.{i,x,y,r,u}) (hsub' : LeadingSubsystemStatement.{i,x,y,r,u'})
    (hd : LeadingDiscriminantStatement.{i,x,y,u,r}) (hd' : LeadingDiscriminantStatement.{i,x,y,u',r})
    (hchart : SubsystemChartStatement.{i,x,y,r,u})
    (hchart' : SubsystemChartStatement.{i,x,y,r,u'})
    (htrans : SubsystemTransportStatement.{i,x,y,r,u})
    (htrans' : SubsystemTransportStatement.{i,x,y,r,u'})
    (hmax : FacetMaxTorusStatement.{i,x,y,r,u,u'})
    (hspec : FacetSpecialStatement.{i,x,y,r,u,u'})
    (hmul : PairedTransportersMulStatement.{i,x,y,r,u,u'})
    (hres : PairedTransportersRestrictStatement.{i,x,y,r,u,u'})
    (hlm : MaxApartmentLeviStatement.{i,x,y,r,u})
    (hlm' : MaxApartmentLeviStatement.{i,x,y,r,u'})
    (hcov : SpecialCoveringStatement.{i,x,y,r,u}) (hcov' : SpecialCoveringStatement.{i,x,y,r,u'}) :
    LeadingCentralizerStatement.{i,x,y,r,u,u',w} :=
  leadingCentralizer_of_squares hre hsub hsub' hd hd' (by
    intro D I R S k _ _ F _ _ _ _ F' _ _ _ _ A B P A' B' P' V _ _ _ e W t v₀ d N hp hr he _
      Y Y' Z _ o o' hpair r h₁ h₂ _
    exact Inherited.pairedSquares_of_pieces hsub hsub' hchart hchart' htrans htrans' hre hmax
      hspec hmul hres hlm hlm' hp hr o o' hcov hcov' he hpair r h₁ h₂)

end Langlands.Endoscopy.Weighted.Facet
