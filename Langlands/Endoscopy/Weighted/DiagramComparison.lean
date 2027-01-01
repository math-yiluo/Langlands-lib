import Langlands.Endoscopy.Weighted.PinnedCenters
import Langlands.Endoscopy.Weighted.CutTori

/-! # Comparison on geometric distributions from a diagram of based data -/

noncomputable section
open Filter Topology MeasureTheory CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.SimultaneousTransfer Langlands.CharZeroLocalField Langlands.LocalField
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Weighted.Unramified
open LogGerm OrbitalGerm OrbitalTranslation Langlands.GroupScheme.RelativeRoot

universe t v w e s d m x y f g a₁ a₂ a₃
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
open Module Classical Nonstandard GMFamily InvariantCut InvariantCut.Characters

namespace ProjectedChart
variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {I J : Type} [Fintype I] [Fintype J] {A : Tests.{t,v}}
  {C : Type s} [TopologicalSpace C] {p : A.Index → C}
variable {G X : Type t} [Group G] {R : Ordinary A} {O : OrbitalSpace A p}
  {c : Chart A X} {P : TwistedSpace G X} {Z : Torus F I →* G}
  {label : Torus F I → C → C} {dim : ℕ} {S : Finset (I → ℤ)}
variable [T2Space C] [LocallyCompactSpace C] [TotallyDisconnectedSpace C]
attribute [local instance] group normed inner finite topY t2Y lcY tdY targetIndex
variable (T : ProjectedChart.{t,v,e,s,m,x,y,f,g,a₁,a₂,a₃} R O dim S c P Z label)

/-- Use exactly the characters of the cut as the ambient exceptional set. -/
def tighten : ProjectedChart.{t,v,e,s,m,x,y,f,g,a₁,a₂,a₃} R O dim T.characters c P Z label :=
  { T with within := Finset.Subset.refl _ }

end ProjectedChart

variable {I J : Type} [Fintype I] [Fintype J]
variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {P : InducedRegular.{t,v,w,t,e,t} F} {H : InducedClasses.{t,v,w,t,e,t,s,t} P}
variable [TopologicalSpace P.L.X] [TopologicalSpace P.L.X']
  [IsTopologicalGroup P.L.M'] [MeasurableSpace P.L.M'] [BorelSpace P.L.M']

set_option backward.isDefEq.respectTransparency false
namespace PinnedCenters
attribute [local instance] affine affine' haar haar'
variable [TopologicalSpace H.K] [IsAlgClosed H.K] (V : PinnedCenters.{t,v,w,e,s,d} H I J)
  {S : Finset (I → ℤ)}
  (T : ProjectedChart.{t,v,e,s,m,x,y,f,g,a₁,0,0}
    P.R H.ordinary P.dim S V.A.chart P.L.P V.Z V.labels.action)

attribute [local instance] ProjectedChart.group ProjectedChart.normed ProjectedChart.inner
  ProjectedChart.finite

/-- Realization of the two pins in the absolute character lattices of a diagram.
The source cut, the ambient dimension bound and the source basis come from the
ordinary chart. -/
structure DiagramData where
  D' : BasedDatum.{0,0,0}
  E : BasedDatum.{0,0,0}
  A : BasedDatum.{0,0,0}
  B : BasedDatum.{0,0,0}
  maps : DiagramTorusMaps T.D D' E A B
  H' : BasedDatum.{0,0,0}
  G' : BasedDatum.{0,0,0}
  table : DiagramRootTable maps
  ambient : DiagramAmbient table H' G'
  period : ∀ i, Function.minimalPeriod maps.θ.indexEquiv (table.ambient i) = table.d i
  Γ' : Type a₂
  [group : Group Γ']
  σ' : Γ' →* D'.datum.Aut
  V' : Type a₃
  [normed : NormedAddCommGroup V']
  [inner : InnerProductSpace ℝ V']
  [finite : FiniteDimensional ℝ V']
  e' : V' ≃ₗ[ℝ] RealCocharacters D'
  M' : Set D'.I
  h' : InvariantCut σ' M'
  c : Basis J ℤ (lattice e' σ' M')
  hr' : IsRootSet (relativeRoots e' σ' Set.univ)
  twist : T.Γ
  hg : T.σ twist = maps.θ
  hk : ∀ x, image e' σ' M' x = 0 ↔ image T.E T.σ T.M (maps.pull x) = 0
  r : T.D.X ≃+ characterLattice V.W.p.torus
  r' : D'.X ≃+ characterLattice V.U.pin.torus
  absolute : roots (V.W.p.inclusion ≫ V.W.i) = Set.range (fun i => r (T.D.datum.root i))
  source : V.W.k = centerMap T.E T.b V.C V.W.p.isSplitTorus r
  target : V.j = centerMap e' c V.C' V.U.pin.isSplitTorus r'
  pull : ∀ x, V.W.lattice (r' x) = r (maps.pull x)

namespace DiagramData
attribute [local instance] group normed inner finite
variable {V T} (D : DiagramData.{t,v,w,e,s,d,m,x,y,f,g,a₁,a₂,a₃} V T)

abbrev characters := (D.h'.rootCoordinates D.e' D.c D.hr').characters
abbrev R := Diagram.matrix D.maps T.E D.e' D.hk T.b D.c

/-- The full diagram determines the restriction in the chosen bases. -/
theorem restriction (χ : characterLattice V.U.pin.torus) :
    V.C.coord (characterLattice.comapHom V.W.k (V.W.lattice χ)) =
      pullChar D.R (V.C'.coord (characterLattice.comapHom V.j χ)) := by
  rw [D.source, D.target]
  exact Diagram.centerMap_restriction T.E T.b V.C V.W.p.isSplitTorus D.r D.maps D.e'
    D.hk D.c V.C' V.U.pin.isSplitTorus D.r' V.W.lattice D.pull χ

include D in
theorem roots_mem (χ : characterLattice V.C.T)
    (hχ : χ ∈ roots (V.W.k ≫ V.W.p.inclusion ≫ V.W.i)) : V.C.coord χ ∈ T.characters := by
  rw [D.source] at hχ
  exact (centerMap_roots T.E T.b V.C V.W.p.isSplitTorus D.r T.h T.hr
    (V.W.p.inclusion ≫ V.W.i) D.absolute χ).mp hχ

attribute [local instance] AuxiliaryRows.ClassLift.group AuxiliaryRows.ClassLift.top
  AuxiliaryRows.ClassLift.tg AuxiliaryRows.ClassLift.meas AuxiliaryRows.ClassLift.borel
  AuxiliaryRows.ClassLift.topX AuxiliaryRows.ClassLift.grp

variable [CharZero F] [T2Space H.K] [SecondCountableTopology P.L.M'] [LocallyCompactSpace P.L.M']

def pair : PairedArcs F T.characters D.characters D.R :=
  Diagram.pairedArcs T.E D.e' T.h D.h' D.hg D.hk T.b D.c D.ambient D.period T.hr D.hr'
    P.bound T.bound

variable
    (rows : ∀ n, AuxiliaryRows (P.aux n) H.q P.L.ambient)
    (lift : ∀ n, AuxiliaryRows.ClassLift.{t,v,t,s,t} (rows n) V.M.σ)
    (matched : MatchedSlices H rows)
    (U : ∀ n, ProjectedChart.{t,v,e,s,m,x,y,f,g,a₁,0,0}
      (P.aux n).ordinary (rows n).O P.dim D.characters
      (lift n).A.chart (lift n).P (lift n).M.z (lift n).M.σ)

include matched U in
/-- The ordinary chart and a diagram fix the parameter on both centers. -/
theorem eq_iff_regular :
    H.endoscopicUnit = H.transferredUnit ↔
      ∀ j, (P.sums j).endoscopic = (P.sums j).transferred :=
  V.eq_iff_regular D.restriction D.pair D.roots_mem rows lift matched T.tighten U

include matched U in
/-- The transferred distribution has finite orbital support and the two
weighted values agree. -/
theorem compare
    (hr : ∀ j, (P.sums j).endoscopic = (P.sums j).transferred)
    (δ : Dist P.B) (hδ : H.stable.OnFiniteOrbits δ) :
    H.ordinary.OnFiniteOrbits (P.L.T.dualMap δ) ∧
      (distributionTower P.tower P.aux).rE P.root P.D.coefficient δ =
        P.R.r (P.L.T.dualMap δ) := by
  let v : geometric P.B (classFilter H.q) := ⟨δ, (H.mem_stable_iff δ).mpr hδ⟩
  exact ⟨(orbitalSupport.{t,v,s}.2.2 P.A H.Y H.p H.ordinary _).mp (H.geometricTransfer v).prop,
    DFunLike.congr_fun ((D.eq_iff_regular rows lift matched U).mpr hr) v⟩

end DiagramData
end PinnedCenters
end Langlands.Endoscopy.Weighted.Unramified
