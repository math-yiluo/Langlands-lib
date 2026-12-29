import Langlands.Endoscopy.Weighted.MeasuredRows
import Langlands.Endoscopy.Weighted.PinnedShifts

/-! # Comparison of weighted forms on stable geometric distributions -/

noncomputable section
open Filter Topology Classical Module Langlands.Endoscopy.SimultaneousTransfer
open Langlands.CharZeroLocalField Langlands.LocalField
namespace Langlands.Endoscopy.Weighted
open GMFamily LogGerm OrbitalGerm Unramified Nonstandard

universe t v w r e l s k m x y d f g a₁ a₂ a₃
variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {I J : Type} [Fintype I] [Fintype J] {A : Tests.{t,v}}
  {C : Type s} [TopologicalSpace C] {p : A.Index → C}

namespace Unramified

namespace InducedClasses
variable {P : InducedRegular.{t,v,w,t,e,l} F} (H : InducedClasses.{t,v,w,t,e,l,s,k} P)

/-- The transpose takes a distribution over one stable class to a
distribution over the corresponding ordinary invariant. -/
theorem transferAt (c : H.C) :
    (geometricAt P.B (classFilter H.q c)).map P.L.T.dualMap ≤
      geometricAt P.A (classFilter H.p (H.d c)) := by
  let _ := H.topIndex
  have near := rowsNear_of_invariants H.matchedInvariants H.d_cont c
  have detects := detects_of_invariants denseDetection P.L.allRows H.q_cont H.eval_cont
    (H.dense.mono P.L.sub) c
  rintro _ ⟨δ, hδ, rfl⟩
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro f hf
  exact (Submodule.mem_dualAnnihilator δ).mp hδ _ (near.transfer_vanishing P.L.transfer detects hf)

theorem transfer_geometric :
    (geometric P.B (classFilter H.q)).map P.L.T.dualMap ≤ geometric P.A (classFilter H.p) := by
  unfold geometric
  rw [Submodule.map_iSup]
  exact iSup_le fun c => (H.transferAt c).trans
    (le_iSup (fun y => geometricAt P.A (classFilter H.p y)) (H.d c))

def geometricTransfer : geometric P.B (classFilter H.q) →ₗ[ℂ] geometric P.A (classFilter H.p) :=
  (P.L.T.dualMap.comp (geometric P.B (classFilter H.q)).subtype).codRestrict _
    (fun δ => H.transfer_geometric ⟨δ.val, δ.prop, rfl⟩)

/-- The ordinary unit form after transfer of stable geometric distributions. -/
def transferredUnit : Module.Dual ℂ (geometric P.B (classFilter H.q)) :=
  (P.R.r.comp (geometric P.A (classFilter H.p)).subtype).comp H.geometricTransfer

/-- The induced endoscopic sum of stable unit forms on the same domain. -/
def endoscopicUnit : Module.Dual ℂ (geometric P.B (classFilter H.q)) :=
  ((distributionTower P.tower P.aux).rE P.root P.D.coefficient).comp
    (geometric P.B (classFilter H.q)).subtype

end InducedClasses

open InvariantCut InvariantCut.Characters OrbitalTranslation
variable {G X : Type t} [Group G] {R : Ordinary A} {O : OrbitalSpace A p}
  {c : Chart A X} {P : TwistedSpace G X} {Z : Torus F I →* G}
  {label : Torus F I → C → C} {dim : ℕ} {S : Finset (I → ℤ)}
section
variable [T2Space C] [LocallyCompactSpace C] [TotallyDisconnectedSpace C]

/-- An ordinary measured calculation on a chart of tests with a prescribed
motion of classes and a central point action. -/
structure MeasuredChart (R : Ordinary A) (O : OrbitalSpace A p) (dim : ℕ)
    (S : Finset (I → ℤ)) (c : Chart A X) (P : TwistedSpace G X) (Z : Torus F I →* G)
    (label : Torus F I → C → C) where
  Γ : Type a₁
  [group : Group Γ]
  D : BasedDatum.{0,a₂,a₃}
  σ : Γ →* D.datum.Aut
  V : Type e
  [normed : NormedAddCommGroup V]
  [inner : InnerProductSpace ℝ V]
  [finite : FiniteDimensional ℝ V]
  E : V ≃ₗ[ℝ] RealCocharacters D
  M : Set D.I
  h : InvariantCut σ M
  b : Basis I ℤ (lattice E σ M)
  hr : IsRootSet (relativeRoots E σ Set.univ)
  bound : Nat.card D.I ≤ dim
  within : (h.rootCoordinates E b hr).characters ⊆ S
  row : (h.rootCoordinates E b hr).Row A
  ambient : row.form ⊤ = R
  [index : TopologicalSpace A.Index]
  Y : h.Interval → Type s
  [topY : ∀ L, TopologicalSpace (Y L)]
  [t2Y : ∀ L, T2Space (Y L)]
  [lcY : ∀ L, LocallyCompactSpace (Y L)]
  [tdY : ∀ L, TotallyDisconnectedSpace (Y L)]
  [targetIndex : ∀ L, TopologicalSpace (row.target L).Index]
  q : ∀ L, (row.target L).Index → Y L
  N : InductionRows E b hr row p q
  Q : ∀ L, OrbitalSpace (row.target L) (q L)
  a : Torus F I → OrbitalTranslation A
  pull : ∀ i f, c.fn ((a i).test f) = c.fn f ∘ P.left (Z i)
  measured : N.MeasuredRows.{t,v,e,s,a₂,a₃,f,g,m,x,y,a₁} O Q a label

namespace MeasuredChart
attribute [local instance] group normed inner finite topY t2Y lcY tdY targetIndex
variable (T : MeasuredChart.{t,v,e,s,m,x,y,f,g,a₁,a₂,a₃} R O dim S c P Z label)

abbrev characters := (T.h.rootCoordinates T.E T.b T.hr).characters

theorem descent [CharZero F]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
    (sep : LeviSeparationStatement.{e,t}) (twist : TwistedRootRestrictionStatement.{t,e,f,g,0})
    {rank : ℕ} (hexp : ExponentialBound F rank dim) (hp : 5 < residueChar F)
    {a' : Torus F I → OrbitalTranslation A} (W : Motion p a' P)
    (hz : W.z = Z) (hl : W.label = label) (hc : W.chart = c) :
    ChartDescent.{t,v,t,e,s,m,t,x,y} R O T.characters c P Z := by
  let _ := T.index
  exact (T.measured.intervals sep hexp T.bound hp).chartDescent sep twist hexp T.bound hp
    T.ambient T.pull W hz hl hc

end MeasuredChart
end

namespace AuxiliaryRows.ClassLift
attribute [local instance] group top tg meas borel sc lc haar topX grp
variable {B : Tests.{t,v}} {q : B.Index → C} {V : Set B.Index} {D : Auxiliary B}
  {U : AuxiliaryRows D q V} {σ : Torus F J → C → C} (L : U.ClassLift.{t,v,t,s,k} σ)
  {S' : Finset (J → ℤ)}

theorem of_measured [CharZero F] (sep : LeviSeparationStatement.{e,t})
    (twist : TwistedRootRestrictionStatement.{t,e,f,g,0})
    {rank : ℕ} (hexp : ExponentialBound F rank dim) (hp : 5 < residueChar F)
    (T : MeasuredChart.{t,v,e,s,m,x,y,f,g,a₁,a₂,a₃}
      D.ordinary U.O dim S' L.A.chart L.P L.M.z L.M.σ) :
    L.Descent.{t,v,t,e,s,k,m,t,x,y} T.characters := by
  obtain ⟨_, W, hz, hl, hc, -⟩ := L.orbits.translations
  exact T.descent sep twist hexp hp W hz hl hc

end AuxiliaryRows.ClassLift

namespace OrbitalShifts
attribute [local instance] group haar haar'
attribute [local instance] AuxiliaryRows.ClassLift.group AuxiliaryRows.ClassLift.top
  AuxiliaryRows.ClassLift.tg AuxiliaryRows.ClassLift.meas AuxiliaryRows.ClassLift.borel
  AuxiliaryRows.ClassLift.topX AuxiliaryRows.ClassLift.grp

set_option maxHeartbeats 900000 in
/-- Compare the measured forms in the original and auxiliary charts. -/
theorem compare_measured [CharZero F] (hp : 5 < residueChar F)
    (sep : LeviSeparationStatement.{e,t}) (twist : TwistedRootRestrictionStatement.{t,e,f,g,0})
    {ι : Type r} (p : ι → InducedRegular.{t,v,w,t,e,l} F)
    (hreg : RegularSupportIdentity (fun i => (p i).L.rows.regular)
      (fun i j => ((p i).sums j).endoscopic) (fun i j => ((p i).sums j).transferred))
    (i : ι) {H : InducedClasses.{t,v,w,t,e,l,s,k} (p i)}
    [TopologicalSpace (p i).L.X] [TopologicalSpace (p i).L.X']
    [IsTopologicalGroup (p i).L.M'] [MeasurableSpace (p i).L.M'] [BorelSpace (p i).L.M']
    [SecondCountableTopology (p i).L.M'] [LocallyCompactSpace (p i).L.M']
    (V : OrbitalShifts.{t,v,w,t,e,l,s,k,d} H I J)
    (T : MeasuredChart.{t,v,e,s,m,x,y,f,g,a₁,a₂,a₃}
      (p i).R H.ordinary (p i).dim V.S V.A.chart (p i).L.P V.Z V.labels.action)
    (U : ∀ n, MeasuredChart.{t,v,e,s,m,x,y,f,g,a₁,a₂,a₃}
      ((p i).aux n).ordinary (V.rows n).O (p i).dim V.S'
      (V.lift n).A.chart (V.lift n).P (V.lift n).M.z (V.lift n).M.σ) :
    H.endoscopicUnit = H.transferredUnit := by
  let _ := (p i).top.t2
  let _ := (p i).top.lc
  let _ := (p i).top.sc
  have hM : IsClosed ((p i).M : Set (p i).R.G) := by
    rw [(p i).levi]
    exact Set.isClosed_centralizer _
  let _ : LocallyCompactSpace (p i).M := hM.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let _ : SecondCountableTopology (p i).M :=
    hM.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  obtain ⟨_, W, hz, hl, hc, -⟩ := V.labels.translations
  have h := compare_subsets hp p hreg i V T.within (fun n => (U n).within)
    (T.descent sep twist (p i).bound hp W hz hl hc)
    (fun n => (V.lift n).of_measured sep twist (p i).bound hp (U n))
  exact LinearMap.ext fun δ => (h δ.val ((H.mem_stable_iff δ.val).mp δ.prop)).2

end OrbitalShifts

namespace PinnedShifts
attribute [local instance] AuxiliaryRows.ClassLift.group AuxiliaryRows.ClassLift.top
  AuxiliaryRows.ClassLift.tg AuxiliaryRows.ClassLift.meas AuxiliaryRows.ClassLift.borel
  AuxiliaryRows.ClassLift.topX AuxiliaryRows.ClassLift.grp

set_option maxHeartbeats 1500000 in
theorem compare_measured [CharZero F] (hp : 5 < residueChar F)
    (sep : LeviSeparationStatement.{e,t}) (twist : TwistedRootRestrictionStatement.{t,e,f,g,0})
    {Index : Type r} (p : Index → InducedRegular.{t,v,w,t,e,t} F)
    (hreg : RegularSupportIdentity (fun i => (p i).L.rows.regular)
      (fun i j => ((p i).sums j).endoscopic) (fun i j => ((p i).sums j).transferred))
    (i : Index) {H : InducedClasses.{t,v,w,t,e,t,s,t} (p i)} [TopologicalSpace H.K]
    [IsAlgClosed H.K] [T2Space H.K]
    [TopologicalSpace (p i).L.X] [TopologicalSpace (p i).L.X']
    [IsTopologicalGroup (p i).L.M'] [MeasurableSpace (p i).L.M'] [BorelSpace (p i).L.M']
    [SecondCountableTopology (p i).L.M'] [LocallyCompactSpace (p i).L.M']
    (V : PinnedShifts.{t,v,w,t,e,s,d} H I J)
    (T : MeasuredChart.{t,v,e,s,m,x,y,f,g,a₁,a₂,a₃}
      (p i).R H.ordinary (p i).dim V.S V.A.chart (p i).L.P V.Z V.labels.action)
    (U : ∀ n, MeasuredChart.{t,v,e,s,m,x,y,f,g,a₁,a₂,a₃}
      ((p i).aux n).ordinary (V.rows n).O (p i).dim V.S'
      (V.lift n).A.chart (V.lift n).P (V.lift n).M.z (V.lift n).M.σ) :
    H.endoscopicUnit = H.transferredUnit :=
  OrbitalShifts.compare_measured hp sep twist p hreg i V.orbital T U

end PinnedShifts
end Unramified
end Langlands.Endoscopy.Weighted
