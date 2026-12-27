import Langlands.Endoscopy.Weighted.CommonCharacters
import Langlands.Endoscopy.Weighted.IntervalDescent

/-! # Comparing stable distributions from the two ordinary Levi intervals -/

noncomputable section
open Filter Topology Classical Module Langlands.Endoscopy.SimultaneousTransfer
open Langlands.CharZeroLocalField Langlands.LocalField
namespace Langlands.Endoscopy.Weighted
open GMFamily LogGerm OrbitalGerm Unramified Nonstandard

universe u v w t r e l s k m x y z d f g a₁ a₂ a₃
variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {I J : Type} [Fintype I] [Fintype J] {A : Tests.{u,v}}
  {C : Type s} [TopologicalSpace C] {p : A.Index → C}

namespace InvariantCut.InductionRows
open Characters
variable {Γ : Type a₁} [Group Γ] {D : BasedDatum.{0,a₂,a₃}} {σ : Γ →* D.datum.Aut}
  {V : Type e} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {E : V ≃ₗ[ℝ] RealCocharacters D}
  {M : Set D.I} {h : InvariantCut σ M} [FiniteDimensional ℝ V]
  {b : Basis I ℤ (lattice E σ M)} {hr : IsRootSet (relativeRoots E σ Set.univ)}
  {P : (h.rootCoordinates E b hr).Row A} [TopologicalSpace A.Index]
  {Y : h.Interval → Type s} [∀ R, TopologicalSpace (Y R)]
  {q : ∀ R, (P.target R).Index → Y R} {N : InductionRows E b hr P p q}
  {K : Type} [Fintype K] {L : h.Interval} {c : Basis K ℤ (lattice E σ L.roots)}
  [TopologicalSpace (P.target L).Index] {a a' : Torus F I → OrbitalTranslation A}

/-- Only the pullback of raw tests enters the translation law in stages. -/
def Stages.changeTranslation (S : N.Stages a L c) (ha : ∀ i, (a i).test = (a' i).test) :
    N.Stages a' L c where
  term := S.term
  translate := S.translate
  stages := S.stages
  move := by
    intro i f j hj
    rw [← ha]
    exact S.move i f j hj

theorem Stages.IntervalTests.changeTranslation {S : N.Stages a L c}
    {O : OrbitalSpace A p} {Q : ∀ R, OrbitalSpace (P.target R) (q R)}
    {label : Torus F I → C → C} {B : O.PointMeasures} {j : O.Relevant} {H : h.Interval}
    (T : S.IntervalTests.{u,v,e,s,t,a₂,a₃,l,f,g,m,x,y,z} O Q label B j H)
    (ha : ∀ i, (a i).test = (a' i).test) :
    Nonempty ((S.changeTranslation ha).IntervalTests.{u,v,e,s,t,a₂,a₃,l,f,g,m,x,y,z}
      O Q label B j H) :=
  ⟨⟨T.d, T.roots, T.pairs, T.slices, T.measures, T.test⟩⟩

end InvariantCut.InductionRows

namespace Unramified
open InvariantCut InvariantCut.Characters OrbitalTranslation
variable {G X : Type u} [Group G] {R : Ordinary A} {O : OrbitalSpace A p}
  {c : Chart A X} {P : TwistedSpace G X} {Z : Torus F I →* G}
  {label : Torus F I → C → C} {dim : ℕ} {S : Finset (I → ℤ)}

/-- An ordinary row on the original center and its proper intervals.
The labels are fixed by the point realization. The indexing of the raw
pullback can be chosen independently of that realization. -/
structure IntervalChart (R : Ordinary A) (O : OrbitalSpace A p) (dim : ℕ)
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
  unit : ∀ g, ‖(O.ω g : ℂ)‖ = 1
  units : ∀ L g, ‖((Q L).ω g : ℂ)‖ = 1
  B : O.PointMeasures
  generators : row.generators = Set.range B.value
  a : Torus F I → OrbitalTranslation A
  pull : ∀ i f, c.fn ((a i).test f) = c.fn f ∘ P.left (Z i)
  original : ∀ j H, (originalRootList E b hr row (B.value j) H).Normalized.{e,t,m,x,y,z}
    (row.factors (B.value j) H) (fun L i => (row.J L.val H).r
      (row.induce L.val ((a i).onDist (B.value j)))) ((row.form H).r (B.value j))
  induced : ∀ j (H L : h.Interval), ⊥ < L → L ≤ H →
    ∃ (K : Type) (_ : Fintype K) (b' : Basis K ℤ (lattice E σ L.roots)) (U : N.Stages a L b'),
      Nonempty (U.IntervalTests.{u,v,e,s,t,a₂,a₃,l,f,g,m,x,y,z} O Q label B j H)

namespace IntervalChart
attribute [local instance] group normed inner finite topY t2Y lcY tdY targetIndex
variable (T : IntervalChart.{u,v,t,e,l,s,m,x,y,z,f,g,a₁,a₂,a₃} R O dim S c P Z label)

abbrev characters := (T.h.rootCoordinates T.E T.b T.hr).characters

theorem descent [CharZero F] [T2Space C] [LocallyCompactSpace C] [TotallyDisconnectedSpace C]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
    (sep : LeviSeparationStatement.{e,t}) (twist : TwistedRootRestrictionStatement.{t,e,f,g,0})
    {rank : ℕ} (hexp : ExponentialBound F rank dim) (hp : 5 < residueChar F)
    {a' : Torus F I → OrbitalTranslation A} (W : Motion p a' P)
    (hz : W.z = Z) (hl : W.label = label) (hc : W.chart = c) :
    ChartDescent.{u,v,t,e,s,m,x,y,z} R O T.characters c P Z := by
  have pull (i : Torus F I) (b : A.Test) : c.fn ((a' i).test b) = c.fn b ∘ P.left (Z i) := by
    rw [← hc, W.pull, hz]
  have ht (i : Torus F I) : (T.a i).test = (a' i).test :=
    LinearMap.ext fun b => c.inj ((T.pull i b).trans (pull i b).symm)
  have hd (i : Torus F I) : (T.a i).onDist = (a' i).onDist := by
    apply congrArg LinearMap.dualMap
    apply LinearMap.ext
    intro b
    obtain ⟨b, rfl⟩ := A.kernel.mkQ_surjective b
    exact congrArg A.classOf (DFunLike.congr_fun (ht i) b)
  refine ⟨a', pull, ?_⟩
  let _ := T.index
  rw (occs := .pos [1]) [← T.ambient]
  refine (InductionRows.descent_of_intervals (N := T.N) (Q := T.Q) W T.unit T.units sep twist
    hexp T.bound hp T.B T.generators ?_ ?_).1
  · intro j H
    simpa only [hd] using T.original j H
  · intro j H L hL hH
    obtain ⟨K, _, b, U, ⟨hU⟩⟩ := T.induced j H L hL hH
    refine ⟨K, inferInstance, b, U.changeTranslation ht, ?_⟩
    rw [hl]
    exact hU.changeTranslation ht

end IntervalChart

namespace AuxiliaryRows.ClassLift
attribute [local instance] group top tg meas borel sc lc haar topX grp
variable {B : Tests.{u,v}} {q : B.Index → C} {V : Set B.Index} {D : Auxiliary B}
  {U : AuxiliaryRows D q V} {σ : Torus F J → C → C} (L : U.ClassLift.{u,v,t,s,k} σ)
  {S' : Finset (J → ℤ)}

theorem of_intervals [CharZero F] (sep : LeviSeparationStatement.{e,t})
    (twist : TwistedRootRestrictionStatement.{t,e,f,g,0})
    {rank : ℕ} (hexp : ExponentialBound F rank dim) (hp : 5 < residueChar F)
    (T : IntervalChart.{u,v,t,e,l,s,m,x,y,z,f,g,a₁,a₂,a₃}
      D.ordinary U.O dim S' L.A.chart L.P L.M.z L.M.σ) :
    L.Descent.{u,v,t,e,s,k,m,x,y,z} T.characters := by
  obtain ⟨_, W, hz, hl, hc, -⟩ := L.orbits.translations
  exact T.descent sep twist hexp hp W hz hl hc

end AuxiliaryRows.ClassLift

namespace OrbitalShifts
attribute [local instance] group haar haar'
attribute [local instance] AuxiliaryRows.ClassLift.group AuxiliaryRows.ClassLift.top
  AuxiliaryRows.ClassLift.tg AuxiliaryRows.ClassLift.meas AuxiliaryRows.ClassLift.borel
  AuxiliaryRows.ClassLift.topX AuxiliaryRows.ClassLift.grp

set_option maxHeartbeats 600000 in
theorem compare_intervals [CharZero F] (hp : 5 < residueChar F)
    (sep : LeviSeparationStatement.{e,t}) (twist : TwistedRootRestrictionStatement.{t,e,f,g,0})
    {ι : Type r} (p : ι → InducedRegular.{u,v,w,t,e,l} F)
    (hreg : RegularSupportIdentity (fun i => (p i).L.rows.regular)
      (fun i j => ((p i).sums j).endoscopic) (fun i j => ((p i).sums j).transferred))
    (i : ι) {H : InducedClasses.{u,v,w,t,e,l,s,k} (p i)}
    [TopologicalSpace (p i).L.X] [TopologicalSpace (p i).L.X']
    [IsTopologicalGroup (p i).L.M'] [MeasurableSpace (p i).L.M'] [BorelSpace (p i).L.M']
    [SecondCountableTopology (p i).L.M'] [LocallyCompactSpace (p i).L.M']
    (V : OrbitalShifts.{u,v,w,t,e,l,s,k,d} H I J)
    (T : IntervalChart.{u,v,t,e,l,s,m,x,y,z,f,g,a₁,a₂,a₃}
      (p i).R H.ordinary (p i).dim V.S V.A.chart (p i).L.P V.Z V.labels.action)
    (U : ∀ n, IntervalChart.{u,v,t,e,l,s,m,x,y,z,f,g,a₁,a₂,a₃}
      ((p i).aux n).ordinary (V.rows n).O (p i).dim V.S'
      (V.lift n).A.chart (V.lift n).P (V.lift n).M.z (V.lift n).M.σ) :
    ∀ δ, H.stable.OnFiniteOrbits δ → H.ordinary.OnFiniteOrbits ((p i).L.T.dualMap δ) ∧
      (distributionTower (p i).tower (p i).aux).rE (p i).root (p i).D.coefficient δ =
        (p i).R.r ((p i).L.T.dualMap δ) := by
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
  exact compare_subsets hp p hreg i V T.within (fun n => (U n).within)
    (T.descent sep twist (p i).bound hp W hz hl hc)
    (fun n => (V.lift n).of_intervals sep twist (p i).bound hp (U n))

end OrbitalShifts
end Unramified
end Langlands.Endoscopy.Weighted
