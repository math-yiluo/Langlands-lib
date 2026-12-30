import Langlands.Endoscopy.Weighted.ProjectedRows
import Langlands.Endoscopy.Weighted.MeasuredComparison

/-! # The stable unit identity and restriction to the strongly regular locus -/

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

/-- A point on the ambient regular locus, viewed in the stable geometric subspace. -/
def regularPoint (j : P.L.rows.regular) : geometric P.B (classFilter H.q) := by
  refine ⟨P.B.eval j.val, ?_⟩
  refine (le_iSup (fun c => geometricAt P.B (classFilter H.q c)) (H.q j.val)) ?_
  refine (Submodule.mem_dualAnnihilator _).mpr fun f hf => ?_
  exact (eventually_comap.mp hf).self_of_nhds j.val rfl

theorem regular_values [CharZero F] (j : P.L.rows.regular) :
    H.endoscopicUnit (H.regularPoint j) = (P.sums j).endoscopic ∧
    H.transferredUnit (H.regularPoint j) = (P.sums j).transferred := by
  obtain ⟨_, h, _⟩ := inducedRegular.{t,v,w,t,0,e,l}.2.2 F Unit (fun _ => P)
  exact h () j

/-- Restriction needs no hypotheses on translation or on the singular integrals. -/
theorem regular_of_eq [CharZero F] (he : H.endoscopicUnit = H.transferredUnit)
    (j : P.L.rows.regular) : (P.sums j).endoscopic = (P.sums j).transferred := by
  obtain ⟨hs, ht⟩ := H.regular_values j
  exact hs.symm.trans ((DFunLike.congr_fun he _).trans ht)

theorem eq_iff_regular [CharZero F] (hp : 5 < residueChar F) (hg : H.Germs)
    (U : InducedShifts H) : H.endoscopicUnit = H.transferredUnit ↔
      ∀ j, (P.sums j).endoscopic = (P.sums j).transferred := by
  refine ⟨H.regular_of_eq, fun h => LinearMap.ext fun δ => ?_⟩
  exact (inducedExtension.{t,v,w,t,0,e,l,s,k}.2 F hp Unit (fun _ => P) (fun _ => h) () H hg U
    δ.val ((H.mem_stable_iff δ.val).mp δ.prop)).2

/-- Apply the pointwise comparison to every member of an induced family. -/
theorem family_iff [CharZero F] (hp : 5 < residueChar F)
    {ι : Type r} (D : ι → InducedRegular.{t,v,w,t,e,l} F)
    (C : ∀ i, InducedClasses.{t,v,w,t,e,l,s,k} (D i))
    (charts : ∀ i, (C i).Germs ∧ Nonempty (InducedShifts (C i))) :
    (∀ i, (C i).endoscopicUnit = (C i).transferredUnit) ↔
      RegularSupportIdentity (fun i => (D i).L.rows.regular)
        (fun i j => ((D i).sums j).endoscopic) (fun i j => ((D i).sums j).transferred) := by
  apply forall_congr'
  intro i
  obtain ⟨hg, ⟨U⟩⟩ := charts i
  exact (C i).eq_iff_regular hp hg U

end InducedClasses

open InvariantCut InvariantCut.Characters OrbitalTranslation
variable {G X : Type t} [Group G] {R : Ordinary A} {O : OrbitalSpace A p}
  {c : Chart A X} {P : TwistedSpace G X} {Z : Torus F I →* G}
  {label : Torus F I → C → C} {dim : ℕ} {S : Finset (I → ℤ)}
section
variable [T2Space C] [LocallyCompactSpace C] [TotallyDisconnectedSpace C]

/-- Ordinary induction data for the shifted test formulas, with the root
coordinates and character inclusion of this chart. -/
structure ProjectedChart (R : Ordinary A) (O : OrbitalSpace A p) (dim : ℕ)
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
  projected : N.ProjectedRows.{t,v,e,s,a₂,a₃,f,g,m,x,y,a₁} O Q a label

namespace ProjectedChart
attribute [local instance] group normed inner finite topY t2Y lcY tdY targetIndex
variable (T : ProjectedChart.{t,v,e,s,m,x,y,f,g,a₁,a₂,a₃} R O dim S c P Z label)

abbrev characters := (T.h.rootCoordinates T.E T.b T.hr).characters

theorem descent [CharZero F]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
    (sep : LeviSeparationStatement.{e,t}) (twist : TwistedRootRestrictionStatement.{t,e,f,g,0})
    {rank : ℕ} (hexp : ExponentialBound F rank dim) (hp : 5 < residueChar F)
    {a' : Torus F I → OrbitalTranslation A} (W : Motion p a' P)
    (hz : W.z = Z) (hl : W.label = label) (hc : W.chart = c) :
    ChartDescent.{t,v,t,e,s,m,t,x,y} R O T.characters c P Z := by
  let _ := T.index
  exact T.projected.chartDescent sep hexp T.bound hp T.ambient T.pull W hz hl hc twist

end ProjectedChart
end

namespace AuxiliaryRows.ClassLift
attribute [local instance] group top tg meas borel sc lc haar topX grp
variable {B : Tests.{t,v}} {q : B.Index → C} {V : Set B.Index} {D : Auxiliary B}
  {U : AuxiliaryRows D q V} {σ : Torus F J → C → C} (L : U.ClassLift.{t,v,t,s,k} σ)
  {S' : Finset (J → ℤ)}

theorem of_projected [CharZero F] (sep : LeviSeparationStatement.{e,t})
    (twist : TwistedRootRestrictionStatement.{t,e,f,g,0})
    {rank : ℕ} (hexp : ExponentialBound F rank dim) (hp : 5 < residueChar F)
    (T : ProjectedChart.{t,v,e,s,m,x,y,f,g,a₁,a₂,a₃}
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

variable {D : InducedRegular.{t,v,w,t,e,l} F} {H : InducedClasses.{t,v,w,t,e,l,s,k} D}
  [TopologicalSpace D.L.X] [TopologicalSpace D.L.X']
  [IsTopologicalGroup D.L.M'] [MeasurableSpace D.L.M'] [BorelSpace D.L.M']
  [SecondCountableTopology D.L.M'] [LocallyCompactSpace D.L.M']
  (V : OrbitalShifts.{t,v,w,t,e,l,s,k,d} H I J)

set_option maxHeartbeats 900000 in
/-- The class germs and deformations on the two centers use a common
pair of character sets, including all the auxiliary nodes. -/
theorem projected [CharZero F] (hp : 5 < residueChar F)
    (sep : LeviSeparationStatement.{e,t}) (twist : TwistedRootRestrictionStatement.{t,e,f,g,0})
    (T : ProjectedChart.{t,v,e,s,m,x,y,f,g,a₁,a₂,a₃}
      D.R H.ordinary D.dim V.S V.A.chart D.L.P V.Z V.labels.action)
    (U : ∀ n, ProjectedChart.{t,v,e,s,m,x,y,f,g,a₁,a₂,a₃}
      (D.aux n).ordinary (V.rows n).O D.dim V.S'
      (V.lift n).A.chart (V.lift n).P (V.lift n).M.z (V.lift n).M.σ) :
    H.Germs ∧ Nonempty (InducedShifts H) := by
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
  exact V.common hp T.within (fun n => (U n).within)
    (T.descent sep twist D.bound hp W hz hl hc)
    (fun n => (V.lift n).of_projected sep twist D.bound hp (U n))

end OrbitalShifts

namespace PinnedShifts
attribute [local instance] AuxiliaryRows.ClassLift.group AuxiliaryRows.ClassLift.top
  AuxiliaryRows.ClassLift.tg AuxiliaryRows.ClassLift.meas AuxiliaryRows.ClassLift.borel
  AuxiliaryRows.ClassLift.topX AuxiliaryRows.ClassLift.grp

set_option maxHeartbeats 1500000 in
theorem eq_iff_regular_of_projected [CharZero F] (hp : 5 < residueChar F)
    (sep : LeviSeparationStatement.{e,t}) (twist : TwistedRootRestrictionStatement.{t,e,f,g,0})
    {D : InducedRegular.{t,v,w,t,e,t} F} {H : InducedClasses.{t,v,w,t,e,t,s,t} D}
    [TopologicalSpace H.K] [IsAlgClosed H.K] [T2Space H.K]
    [TopologicalSpace D.L.X] [TopologicalSpace D.L.X']
    [IsTopologicalGroup D.L.M'] [MeasurableSpace D.L.M'] [BorelSpace D.L.M']
    [SecondCountableTopology D.L.M'] [LocallyCompactSpace D.L.M']
    (V : PinnedShifts.{t,v,w,t,e,s,d} H I J)
    (T : ProjectedChart.{t,v,e,s,m,x,y,f,g,a₁,a₂,a₃}
      D.R H.ordinary D.dim V.S V.A.chart D.L.P V.Z V.labels.action)
    (U : ∀ n, ProjectedChart.{t,v,e,s,m,x,y,f,g,a₁,a₂,a₃}
      (D.aux n).ordinary (V.rows n).O D.dim V.S'
      (V.lift n).A.chart (V.lift n).P (V.lift n).M.z (V.lift n).M.σ) :
    H.endoscopicUnit = H.transferredUnit ↔
      ∀ j, (D.sums j).endoscopic = (D.sums j).transferred := by
  obtain ⟨hg, ⟨W⟩⟩ := V.orbital.projected hp sep twist T U
  exact H.eq_iff_regular hp hg W

end PinnedShifts
end Unramified
end Langlands.Endoscopy.Weighted
