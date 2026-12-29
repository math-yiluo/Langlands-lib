import Langlands.Endoscopy.Weighted.OrbitalBasis
import Langlands.Endoscopy.Weighted.IntervalCharts

/-! # Descent on a basis of measured rational orbits -/

noncomputable section
open Filter Topology Classical Module Langlands.Endoscopy.SimultaneousTransfer
open scoped RealInnerProductSpace
namespace Langlands.Endoscopy.Weighted
open GMFamily LogGerm OrbitalGerm Unramified BasisRestriction LeviRootRow
open Langlands.CharZeroLocalField
universe u v w s t x y l f g m l₁ l₂ l₃ z r

section
variable {A : Tests.{u,v}} {C : Type s} [TopologicalSpace C] {p : A.Index → C}
  {O : OrbitalSpace A p}

namespace OrbitalGerm.OrbitalSpace.PointMeasures

theorem hasValues_basic (M : O.PointMeasures) (c : C) :
    O.HasValues c (Set.range M.basicValue) := by
  apply M.hasValues_of_representatives
  intro i _
  let k : O.RelevantOrbit := ⟨_, i, rfl⟩
  exact ⟨OrbitalSpace.representative k,
    Quotient.exact (OrbitalSpace.representative_spec k).symm, k, rfl⟩

end OrbitalGerm.OrbitalSpace.PointMeasures

namespace Unramified.WeightedDescent
variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {I : Type} [Fintype I] {S : Finset (I → ℤ)}
  (D : WeightedDescent A S) (a : Torus F I → OrbitalTranslation A)

variable [CharZero F] [T2Space C] [LocallyCompactSpace C] [TotallyDisconnectedSpace C]
  [SemilatticeSup D.diagram.Ambient] [OrderBot D.diagram.Ambient] [Fintype D.diagram.Ambient]
  (P : D.FlatData.{u,v,w}) (M : O.PointMeasures)
  {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] {Z : TwistedSpace G X}

/-- It suffices to check the integral identities on one measured point of
each relevant rational orbit for the original Levi. -/
theorem descent_of_basis (motion : OrbitalTranslation.Motion p a Z)
    (hu : ∀ g, ‖(O.ω g : ℂ)‖ = 1) (hS : SeparatesConstants F S)
    (hgen : D.generators = Set.range M.basicValue)
    (hpair : ∀ i H, M.basicValue i ∈ D.originalPairs.{u,v,t,w,m,x,y,z} (fun r => (a r).onDist) H)
    (hind : ∀ i H l, P.InducedOrbits.{u,v,t,s,w,m,x,y,z} (fun r => (a r).onDist)
      (M.basicValue i) H (D.diagram.larger H l)) :
    UnitDescent.{u,v,t,w,s,m,x,y,z} (D.form D.top) O S a ∧
    ∀ γ ∈ geometric A (classFilter p),
      Expansion S coordinateRadius (fun r => (D.form D.top).r ((a r).onDist γ)) ((D.form D.top).r γ) := by
  have horb : P.UnitOrbits.{u,v,t,s,w,m,x,y,z} (fun r => (a r).onDist) := by
    unfold FlatData.UnitOrbits
    rw [space, hgen]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩ H
      exact D.original_of_pair hS (hpair i H)
    · rintro _ ⟨i, rfl⟩
      exact hind i
    · rintro r _ ⟨i, rfl⟩
      rw [M.span_basicValue hu, ← M.span hu]
      exact M.translated motion hu (OrbitalSpace.representative i) r
  refine ⟨⟨hu, D, inferInstance, inferInstance, inferInstance, P, rfl, horb, ?_⟩, ?_⟩
  · rw [hgen]
    exact M.hasValues_basic
  · rw [← M.span_basicValue hu, ← hgen]
    exact (deformationGerms.{u,v,t,s,w,m,x,y,z} F I S hS A D P _ horb).2.2.2

end Unramified.WeightedDescent
end

namespace InvariantCut.InductionRows
open Nonstandard Characters
variable {Γ : Type r} [Group Γ] {D : BasedDatum.{0,x,y}} {σ : Γ →* D.datum.Aut}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D}
  {M : Set D.I} {h : InvariantCut σ M} [FiniteDimensional ℝ V]
  {I : Type} [Fintype I] {b : Basis I ℤ (lattice e σ M)}
  {hr : IsRootSet (relativeRoots e σ Set.univ)} {A : Tests.{u,v}}
  {P : (h.rootCoordinates e b hr).Row A}
  {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {a : Torus F I → OrbitalTranslation A}
  {C : Type s} [TopologicalSpace C] [TopologicalSpace A.Index] {p : A.Index → C}
  {Y : h.Interval → Type s} [∀ R, TopologicalSpace (Y R)]
  {q : ∀ R, (P.target R).Index → Y R} {N : InductionRows e b hr P p q}
  {K : Type} [Fintype K] {L : h.Interval} {c : Basis K ℤ (lattice e σ L.roots)}
  [TopologicalSpace (P.target L).Index] (S : N.Stages a L c)
  {O : OrbitalSpace A p} {Q : ∀ R, OrbitalSpace (P.target R) (q R)}
  {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] {Z : TwistedSpace G X}

variable [∀ R, TopologicalSpace (P.target R).Index]

/-- One original test per basis element and upper endpoint, with the
corresponding induced tests at all intermediate levels. -/
structure BasisIntervals (N : InductionRows e b hr P p q) (O : OrbitalSpace A p)
    (Q : ∀ R, OrbitalSpace (P.target R) (q R)) (a : Torus F I → OrbitalTranslation A)
    (label : Torus F I → C → C) where
  unit : ∀ g, ‖(O.ω g : ℂ)‖ = 1
  units : ∀ R g, ‖((Q R).ω g : ℂ)‖ = 1
  B : O.PointMeasures
  generators : P.generators = Set.range B.basicValue
  original : ∀ j H, (originalRootList e b hr P (B.basicValue j) H).Normalized.{w,t,m,l₁,l₂,l₃}
    (P.factors (B.basicValue j) H) (fun R i => (P.J R.val H).r
      (P.induce R.val ((a i).onDist (B.basicValue j)))) ((P.form H).r (B.basicValue j))
  induced : ∀ j (H L : h.Interval), ⊥ < L → L ≤ H →
    ∃ (K : Type) (_ : Fintype K) (c : Basis K ℤ (lattice e σ L.roots)) (S : N.Stages a L c),
      Nonempty (S.IntervalTests.{u,v,w,s,t,x,y,l,f,g,m,l₁,l₂,l₃} O Q label B
        (OrbitalSpace.representative j) H)

variable [CharZero F] [T2Space C] [LocallyCompactSpace C] [TotallyDisconnectedSpace C]
  [∀ R, T2Space (Y R)] [∀ R, LocallyCompactSpace (Y R)] [∀ R, TotallyDisconnectedSpace (Y R)]
  (W : OrbitalTranslation.Motion p a Z) (hu : ∀ g, ‖(O.ω g : ℂ)‖ = 1)
  (hv : ∀ R g, ‖((Q R).ω g : ℂ)‖ = 1) (sep : LeviSeparationStatement.{w,t})
  (twist : TwistedRootRestrictionStatement.{t,w,f,g,0})
  {rank dim : ℕ} (hexp : ExponentialBound F rank dim)
  (hdim : Nat.card D.I ≤ dim) (hp : 5 < residueChar F)


include hu hv sep twist hexp hdim hp in
theorem descent_of_basic_intervals (B : O.PointMeasures) (hgen : P.generators = Set.range B.basicValue)
    (ho : ∀ j H, (originalRootList e b hr P (B.basicValue j) H).Normalized.{w,t,m,l₁,l₂,l₃}
      (P.factors (B.basicValue j) H) (fun R i => (P.J R.val H).r
        (P.induce R.val ((a i).onDist (B.basicValue j)))) ((P.form H).r (B.basicValue j)))
    (ht : ∀ j (H L : h.Interval), ⊥ < L → L ≤ H →
      ∃ (K : Type) (_ : Fintype K) (c : Basis K ℤ (lattice e σ L.roots)) (S : N.Stages a L c),
        Nonempty (S.IntervalTests.{u,v,w,s,t,x,y,l,f,g,m,l₁,l₂,l₃} O Q W.label B
          (OrbitalSpace.representative j) H)) :
    UnitDescent.{u,v,t,w,s,m,l₁,l₂,l₃} (P.form ⊤) O (h.rootCoordinates e b hr).characters a ∧
    ∀ γ ∈ geometric A (classFilter p),
      Expansion (h.rootCoordinates e b hr).characters coordinateRadius
        (fun r => (P.form ⊤).r ((a r).onDist γ)) ((P.form ⊤).r γ) := by
  have hs : SeparatesConstants F (h.rootCoordinates e b hr).characters :=
    separates e b hr sep hexp hdim hp
  refine P.descent.descent_of_basis a P.flatData B W hu hs hgen ?_ ?_
  · intro j H
    exact P.original_of_moving (T := upperRow e hr H) ((ho j H).moving (h.fixedSpaces_sup e) hs)
  · intro j H l
    obtain ⟨K, _, c, S, ⟨T⟩⟩ := ht j H l.val l.property.1 l.property.2
    exact S.induced_of_intervals W hu hv sep twist hexp hdim hp T

open OrbitalTranslation

include sep twist hexp hdim hp in
/-- The chart for the motion may use a different indexing of orbital tests. -/
theorem BasisIntervals.chartDescent {label : Torus F I → C → C}
    (T : BasisIntervals.{u,v,w,s,t,x,y,l,f,g,m,l₁,l₂,l₃,r} N O Q a label)
    {G X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
    {Z : TwistedSpace G X} {z : Torus F I →* G} {d : Chart A X} {R : Ordinary A}
    (ambient : P.form ⊤ = R) (pull : ∀ i f, d.fn ((a i).test f) = d.fn f ∘ Z.left (z i))
    {a' : Torus F I → OrbitalTranslation A} (U : Motion p a' Z)
    (hz : U.z = z) (hl : U.label = label) (hc : U.chart = d) :
    ChartDescent.{u,v,t,w,s,m,l₁,l₂,l₃} R O (h.rootCoordinates e b hr).characters d Z z := by
  have pull' (i : Torus F I) (b : A.Test) : d.fn ((a' i).test b) = d.fn b ∘ Z.left (z i) := by
    rw [← hc, U.pull, hz]
  have ht (i : Torus F I) : (a i).test = (a' i).test :=
    LinearMap.ext fun b => d.inj ((pull i b).trans (pull' i b).symm)
  have hd (i : Torus F I) : (a i).onDist = (a' i).onDist := by
    apply congrArg LinearMap.dualMap
    apply LinearMap.ext
    intro b
    obtain ⟨b, rfl⟩ := A.kernel.mkQ_surjective b
    exact congrArg A.classOf (DFunLike.congr_fun (ht i) b)
  refine ⟨a', pull', ?_⟩
  rw [← ambient]
  refine (descent_of_basic_intervals (N := N) (Q := Q) U T.unit T.units sep twist
    hexp hdim hp T.B T.generators ?_ ?_).1
  · intro j H
    simpa only [hd] using T.original j H
  · intro j H L hL hH
    obtain ⟨K, _, c, S, ⟨hS⟩⟩ := T.induced j H L hL hH
    refine ⟨K, inferInstance, c, S.changeTranslation ht, ?_⟩
    rw [hl]
    exact hS.changeTranslation ht

end InvariantCut.InductionRows
end Langlands.Endoscopy.Weighted
