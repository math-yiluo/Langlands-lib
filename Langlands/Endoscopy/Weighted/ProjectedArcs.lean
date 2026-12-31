import Langlands.Endoscopy.Weighted.IntervalArcs
import Langlands.Endoscopy.Weighted.OrbitalArcs

/-! # Ordinary and auxiliary descent on projected orbital charts -/

noncomputable section
open Filter Topology Classical Module Langlands.Endoscopy.SimultaneousTransfer
open Langlands.CharZeroLocalField
namespace Langlands.Endoscopy.Weighted
open GMFamily LogGerm OrbitalGerm Unramified Nonstandard LeviRootRow BasisRestriction
universe t v w s x y f g m l₁ l₂ r
variable {A : Tests.{t,v}} {C : Type s} [TopologicalSpace C] {p : A.Index → C}
  {O : OrbitalSpace A p} {I : Type} [Fintype I]
  {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

namespace InvariantCut.InductionRows
open Characters OrbitalTranslation OrbitalSpace
attribute [local instance] UnitVolume.haar
variable {Γ : Type r} [Group Γ] {D : BasedDatum.{0,x,y}} {σ : Γ →* D.datum.Aut}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D}
  {M : Set D.I} {h : InvariantCut σ M} [FiniteDimensional ℝ V]
  {b : Basis I ℤ (lattice e σ M)} {hr : IsRootSet (relativeRoots e σ Set.univ)}
  {P : (h.rootCoordinates e b hr).Row A} [TopologicalSpace A.Index]
  {Y : h.Interval → Type s} [∀ R, TopologicalSpace (Y R)]
  {q : ∀ R, (P.target R).Index → Y R} {N : InductionRows e b hr P p q}
  {a : Torus F I → OrbitalTranslation A} {Q : ∀ R, OrbitalSpace (P.target R) (q R)}
  {K : Type} [Fintype K] {L : h.Interval} {c : Basis K ℤ (lattice e σ L.roots)}
  [∀ R, TopologicalSpace (P.target R).Index] (S : N.Stages a L c)
  [T2Space C] [LocallyCompactSpace C] [TotallyDisconnectedSpace C]
  [∀ R, T2Space (Y R)] [∀ R, LocallyCompactSpace (Y R)] [∀ R, TotallyDisconnectedSpace (Y R)]
variable {label : Torus F I → C → C}
  {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] {Z : TwistedSpace G X} {z : Torus F I →* G}
  {a' : Torus F I → OrbitalTranslation A}

namespace ProjectedRows
variable (U : ProjectedRows.{t,v,w,s,x,y,f,g,m,l₁,l₂,r} N O Q a label)
  [CharZero F] {rank dim : ℕ} (hexp : ExponentialBound F rank dim) (hdim : Nat.card D.I ≤ dim)

/-- Recover the normalized tests on every interval using the same ambient bound. -/
def arcIntervals (W : Motion p a' Z) (hz : W.z = z) (hl : W.label = label)
    (ht : ∀ r, (a r).test = (a' r).test) :
    BasisIntervals.{t,v,w,s,t,x,y,t,f,g,m,t,l₁,l₂,r} N O Q a label where
  unit := U.unit
  units := U.units
  B := U.B
  generators := U.generators
  original j H := by
    have hn := (U.presents j H).normalized (separates_of_bound e b hr hexp hdim)
    rw [U.basis H j] at hn
    exact hn
  induced j H L hL hh := by
    obtain ⟨K, _, c, S, ⟨T⟩⟩ := U.proper H L hL hh
    exact ⟨K, inferInstance, c, S,
      ⟨T.tests (separates_of_bound e c hr hexp hdim) j (U.moving W hz hl ht j H)⟩⟩

include U hexp hdim in
theorem chartDescent_of_bound {G X : Type t} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace X] {Z : TwistedSpace G X} {z : Torus F I →* G}
    {d : Chart A X} {R : Ordinary A} (ambient : P.form ⊤ = R)
    (pull : ∀ r f, d.fn ((a r).test f) = d.fn f ∘ Z.left (z r))
    (W : Motion p a' Z) (hz : W.z = z) (hl : W.label = label) (hc : W.chart = d)
    (twist : TwistedRootRestrictionStatement.{t,w,f,g,0}) :
    ChartDescent.{t,v,t,w,s,m,t,l₁,l₂} R O (h.rootCoordinates e b hr).characters d Z z := by
  have ht (r : Torus F I) : (a r).test = (a' r).test := by
    refine LinearMap.ext fun f => d.inj ((pull r f).trans ?_)
    rw [← hc, W.pull, hz]
  exact (U.arcIntervals hexp hdim W hz hl ht).chartDescent_of_bound twist hexp hdim
    ambient W hz hl hc ht

end ProjectedRows
end InvariantCut.InductionRows

namespace Unramified
open Langlands.LocalField
universe e l k d a₁ a₂ a₃
variable {J : Type} [Fintype J]
open InvariantCut InvariantCut.Characters OrbitalTranslation
variable {G X : Type t} [Group G] {R : Ordinary A}
  {c : Chart A X} {P : TwistedSpace G X} {Z : Torus F I →* G}
  {label : Torus F I → C → C} {dim : ℕ} {S : Finset (I → ℤ)}
section
variable [T2Space C] [LocallyCompactSpace C] [TotallyDisconnectedSpace C]
namespace ProjectedChart
attribute [local instance] group normed inner finite topY t2Y lcY tdY targetIndex
variable (T : ProjectedChart.{t,v,e,s,m,x,y,f,g,a₁,a₂,a₃} R O dim S c P Z label)

theorem descent_of_bound [CharZero F]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
    (twist : TwistedRootRestrictionStatement.{t,e,f,g,0})
    {rank : ℕ} (hexp : ExponentialBound F rank dim)
    {a' : Torus F I → OrbitalTranslation A} (W : Motion p a' P)
    (hz : W.z = Z) (hl : W.label = label) (hc : W.chart = c) :
    ChartDescent.{t,v,t,e,s,m,t,x,y} R O T.characters c P Z := by
  let _ := T.index
  exact T.projected.chartDescent_of_bound hexp T.bound T.ambient T.pull W hz hl hc twist

end ProjectedChart
end

namespace AuxiliaryRows.ClassLift
attribute [local instance] group top tg meas borel sc lc haar topX grp
variable {B : Tests.{t,v}} {q : B.Index → C} {V : Set B.Index} {D : Auxiliary B}
  {U : AuxiliaryRows D q V} {σ : Torus F J → C → C} (L : U.ClassLift.{t,v,t,s,k} σ)
  {S' : Finset (J → ℤ)}

theorem of_projected_bound [CharZero F]
    (twist : TwistedRootRestrictionStatement.{t,e,f,g,0})
    {rank : ℕ} (hexp : ExponentialBound F rank dim)
    (T : ProjectedChart.{t,v,e,s,m,x,y,f,g,a₁,a₂,a₃}
      D.ordinary U.O dim S' L.A.chart L.P L.M.z L.M.σ) :
    L.Descent.{t,v,t,e,s,k,m,t,x,y} T.characters := by
  obtain ⟨_, W, hz, hl, hc, -⟩ := L.orbits.translations
  exact T.descent_of_bound twist hexp W hz hl hc

end AuxiliaryRows.ClassLift

namespace OrbitalShifts
attribute [local instance] group haar haar'
attribute [local instance] AuxiliaryRows.ClassLift.group AuxiliaryRows.ClassLift.top
  AuxiliaryRows.ClassLift.tg AuxiliaryRows.ClassLift.meas AuxiliaryRows.ClassLift.borel
  AuxiliaryRows.ClassLift.topX AuxiliaryRows.ClassLift.grp

variable {D : InducedRegular.{t,v,w,t,e,l} F} {H : InducedClasses.{t,v,w,t,e,l,s,k} D}
  [TopologicalSpace D.L.X] [TopologicalSpace D.L.X']
  [IsTopologicalGroup D.L.M'] [MeasurableSpace D.L.M'] [BorelSpace D.L.M']
  [SecondCountableTopology D.L.M'] [LocallyCompactSpace D.L.M']
  (V : OrbitalShifts.{t,v,w,t,e,l,s,k,d} H I J)

set_option maxHeartbeats 900000 in
/-- Construct the common chart family, allowing distinct character sets
for the ordinary form and every auxiliary form. -/
def projectedFamily [CharZero F] (twist : TwistedRootRestrictionStatement.{t,e,f,g,0})
    (T : ProjectedChart.{t,v,e,s,m,x,y,f,g,a₁,a₂,a₃}
      D.R H.ordinary D.dim V.S V.A.chart D.L.P V.Z V.labels.action)
    (U : ∀ n, ProjectedChart.{t,v,e,s,m,x,y,f,g,a₁,a₂,a₃}
      (D.aux n).ordinary (V.rows n).O D.dim V.S'
      (V.lift n).A.chart (V.lift n).P (V.lift n).M.z (V.lift n).M.σ) :
    ChartFamily.{t,v,w,e,l,s,k,m,t,x,y,d} V where
  roots := T.characters
  other n := (U n).characters
  within := T.within
  within' n := (U n).within
  auxiliary n := (V.lift n).of_projected_bound twist D.bound (U n)
  ordinary := by
    let _ := D.top.t2
    let _ := D.top.lc
    let _ := D.top.sc
    have hM : IsClosed (D.M : Set D.R.G) := by
      rw [D.levi]
      exact Set.isClosed_centralizer _
    let _ : LocallyCompactSpace D.M := hM.isClosedEmbedding_subtypeVal.locallyCompactSpace
    let _ : SecondCountableTopology D.M :=
      hM.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
    obtain ⟨_, W, hz, hl, hc, -⟩ := V.labels.translations
    exact T.descent_of_bound twist D.bound W hz hl hc

end OrbitalShifts

namespace PinnedShifts
attribute [local instance] AuxiliaryRows.ClassLift.group AuxiliaryRows.ClassLift.top
  AuxiliaryRows.ClassLift.tg AuxiliaryRows.ClassLift.meas AuxiliaryRows.ClassLift.borel
  AuxiliaryRows.ClassLift.topX AuxiliaryRows.ClassLift.grp

variable [CharZero F]
    (twist : TwistedRootRestrictionStatement.{t,e,f,g,0})
    {D : InducedRegular.{t,v,w,t,e,t} F} {H : InducedClasses.{t,v,w,t,e,t,s,t} D}
    [TopologicalSpace H.K] [IsAlgClosed H.K] [T2Space H.K]
    [TopologicalSpace D.L.X] [TopologicalSpace D.L.X']
    [IsTopologicalGroup D.L.M'] [MeasurableSpace D.L.M'] [BorelSpace D.L.M']
    [SecondCountableTopology D.L.M'] [LocallyCompactSpace D.L.M']
    (V : PinnedShifts.{t,v,w,t,e,s,d} H I J)
    (hs : 5 < residueChar F ∨ ∀ α ∈ V.S, -α ∈ V.S)
    (T : ProjectedChart.{t,v,e,s,m,x,y,f,g,a₁,a₂,a₃}
      D.R H.ordinary D.dim V.S V.A.chart D.L.P V.Z V.labels.action)
    (U : ∀ n, ProjectedChart.{t,v,e,s,m,x,y,f,g,a₁,a₂,a₃}
      (D.aux n).ordinary (V.rows n).O D.dim V.S'
      (V.lift n).A.chart (V.lift n).P (V.lift n).M.z (V.lift n).M.σ)

include twist V hs T U

set_option maxHeartbeats 1500000 in
theorem eq_iff_regular_of_projected_bound :
    H.endoscopicUnit = H.transferredUnit ↔
      ∀ j, (D.sums j).endoscopic = (D.sums j).transferred :=
  (V.orbital.projectedFamily twist T U).eq_iff_regular hs

set_option maxHeartbeats 1500000 in
/-- The comparison with the original Haar coordinates and the original transfer. -/
theorem compare_projected (hr : ∀ j, (D.sums j).endoscopic = (D.sums j).transferred)
    (δ : Dist D.B) (hδ : H.stable.OnFiniteOrbits δ) :
    H.ordinary.OnFiniteOrbits (D.L.T.dualMap δ) ∧
      (distributionTower D.tower D.aux).rE D.root D.D.coefficient δ =
        D.R.r (D.L.T.dualMap δ) :=
  (V.orbital.projectedFamily twist T U).compare hs hr δ hδ

end PinnedShifts
end Unramified
end Langlands.Endoscopy.Weighted
