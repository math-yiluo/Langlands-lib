import Langlands.Endoscopy.Weighted.GenericInduction
import Langlands.Endoscopy.Weighted.OrbitRepresentatives
import Langlands.Endoscopy.Weighted.EquisingularImage
import Langlands.Endoscopy.Weighted.SliceMotion

/-! # Ordinary descent from parabolic presentations on the Levi intervals -/

noncomputable section
open MeasureTheory Filter Topology Module MulAction Classical Langlands.Endoscopy.SimultaneousTransfer
open scoped RealInnerProductSpace
namespace Langlands.Endoscopy.Weighted
open OrbitalGerm LogGerm GMFamily Unramified LeviRootRow Nonstandard
open Langlands.CharZeroLocalField

universe u v w s t x y f g m l₁ l₂ l₃
variable {A : Tests.{u,v}} {C : Type s} [TopologicalSpace C] [TopologicalSpace A.Index]
  {p : A.Index → C} {O : OrbitalSpace A p}
  {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

namespace Unramified.ConstantTermRows
variable {B : Tests.{u,v}} {Y : Type s} [TopologicalSpace Y] {q : B.Index → Y}
  {Q : OrbitalSpace B q}

/-- A principal open at the source point and a normalized parabolic
formula. Only one selected value is needed on each contributing orbit. -/
def OnInducedOrbits (N : ConstantTermRows p q) (F : Type t) [Field F] [TopologicalSpace F]
    (D : O.PointMeasures) (j : O.Relevant) (H : Q.PointMeasures) (U : Set (Dist B)) : Prop :=
  SFinite (D.measure j).ν ∧
  ∃ (G : Type u) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
    (_ : MeasurableSpace G) (_ : BorelSpace G) (_ : T2Space G) (_ : LocallyCompactSpace G)
    (_ : SecondCountableTopology G) (M : Type u) (_ : Group M) (_ : TopologicalSpace M)
    (T : TwistedSpace G Q.X) (S : TwistedSpace M O.X) (P : ParabolicChart T S)
    (_ : SFinite P.du) (_ : SFinite P.dk) (ω : G →* ℂˣ) (hω : Continuous fun g => (ω g : ℂ))
    (V : Set Q.X) (E : Type t) (_ : AddCommGroup E) (_ : Module F E) (_ : TopologicalSpace E)
    (_ : IsModuleTopology F E) (_ : MeasurableSpace E) (_ : BorelSpace E),
    (∀ k : P.K, ‖(ω k.val : ℂ)‖ = 1) ∧
    (∀ a, O.test (P.constantTest ω hω a) = N.onTests (Q.test a)) ∧
    (∀ g : O.G, ∃ m, g • j.val = S.conj m j.val) ∧
    (∀ g z, ∃ k : Q.G, T.conj g z = k • z) ∧
    V ⊆ Q.π ⁻¹' {N.classes (O.π j.val)} ∧ (∀ (g : Q.G) z, g • z ∈ V ↔ z ∈ V) ∧
    Nonempty (RadicalOpen P j.val V F E) ∧
    ∀ i : Q.Relevant, i.val ∈ V → ∃ k : Q.Relevant, i.val ∈ orbit Q.G k.val ∧ H.value k ∈ U

theorem OnInducedOrbits.detected [T2Space C] [LocallyCompactSpace C] [TotallyDisconnectedSpace C]
    [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
    {N : ConstantTermRows p q} {D : O.PointMeasures} {j : O.Relevant}
    {H : Q.PointMeasures} {U : Set (Dist B)} (d : N.OnInducedOrbits F D j H U)
    (hu : ∀ g, ‖(Q.ω g : ℂ)‖ = 1) :
    N.Detected H (O.π j.val) (D.value j) U := by
  obtain ⟨hf, G, _, _, _, _, _, _, _, _, M, _, _, T, S, P, _, _, ω, hω, V, E, _, _, _, _, _, _,
    unit, ht, source, target, sub, inv, ⟨R⟩, sel⟩ := d
  have ha := ae_inducedPoint (D.measure j) source target _ sub inv R.ae
  have hc := (D.measure j).concentrated P ω j.property (D.descends j) unit N hω ht
    (D.represents j) ha
  exact (N.detected_iff H _ _ U).mpr
    (H.span_of_representatives hu (N.localize _ (D.localize j)) sub inv hc sel)

end Unramified.ConstantTermRows

namespace InvariantCut.InductionRows
open Characters
variable {Γ : Type*} [Group Γ] {D : BasedDatum.{0,x,y}} {σ : Γ →* D.datum.Aut}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D}
  {M : Set D.I} {h : InvariantCut σ M} [FiniteDimensional ℝ V]
  {I : Type} [Fintype I] {b : Basis I ℤ (lattice e σ M)}
  {hr : IsRootSet (relativeRoots e σ Set.univ)} {P : (h.rootCoordinates e b hr).Row A}
  {a : Torus F I → OrbitalTranslation A}
  {Y : h.Interval → Type s} [∀ R, TopologicalSpace (Y R)]
  {q : ∀ R, (P.target R).Index → Y R} {N : InductionRows e b hr P p q}
  {K : Type} [Fintype K] {L : h.Interval} {c : Basis K ℤ (lattice e σ L.roots)}
  [∀ R, TopologicalSpace (P.target R).Index] (S : N.Stages a L c)
  {Q : ∀ R, OrbitalSpace (P.target R) (q R)}

/-- The moving pairs refer to the first center. The slices use the
intermediate center and selection takes place on its unshifted fiber. -/
structure Stages.IntervalPresentation (O : OrbitalSpace A p)
    (Q : ∀ R, OrbitalSpace (P.target R) (q R)) (label : Torus F I → C → C)
    (B : O.PointMeasures) (j : O.Relevant) (H : h.Interval) where
  d : (K → ℤ) → ℝ
  roots : CentralizerRootData.{t,w,f,g} F
    ((h.fixedSpaces e).relative L)ᗮ (restrictIndex e b hr P L c (B.value j) H)
    ((h.rootCoordinates e b hr).vec ∘ P.chars (B.value j) H)
    (fun i => combine e c (fun k => (i.val k : ℝ))) (P.factors (B.value j) H) (fun i => d i.val)
  points : N.PointRows Q B (fun i => label i (O.π j.val)) H
  motion : N.SliceMotions Q c label (O.π j.val) H
  measures : (Q L).PointMeasures
  selection : (N.term L).OnInducedOrbits F B j measures
    (S.intervalPoints.{u,v,w,s,t,x,y,m,l₁,l₂,l₃} (B.value j) H d)

variable [CharZero F] [T2Space C] [LocallyCompactSpace C] [TotallyDisconnectedSpace C]
  [∀ R, T2Space (Y R)] [∀ R, LocallyCompactSpace (Y R)] [∀ R, TotallyDisconnectedSpace (Y R)]
  (hv : ∀ R g, ‖((Q R).ω g : ℂ)‖ = 1)

variable {S} in
def Stages.IntervalPresentation.tests {B : O.PointMeasures} {j : O.Relevant}
    {H : h.Interval} {label : Torus F I → C → C}
    (T : S.IntervalPresentation.{u,v,w,s,t,x,y,f,g,m,l₁,l₂,l₃} O Q label B j H)
    (unit : ∀ g, ‖((Q L).ω g : ℂ)‖ = 1) :
    S.IntervalTests.{u,v,w,s,t,x,y,t,f,g,m,l₁,l₂,l₃} O Q label B j H where
  d := T.d
  roots := T.roots
  pairs := T.points.interval L
  slices := T.motion.slices
  measures := T.measures
  test := ((N.term L).detected_value_iff T.measures _ B j).mp (T.selection.detected unit)

include hv in
/-- The ordinary germ for every geometric distribution. The root and
arithmetic comparisons are explicit inputs. -/
theorem descent_of_presentations {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace X] {Z : TwistedSpace G X}
    (W : OrbitalTranslation.Motion p a Z) (hu : ∀ g, ‖(O.ω g : ℂ)‖ = 1)
    (sep : LeviSeparationStatement.{w,t}) (twist : TwistedRootRestrictionStatement.{t,w,f,g,0})
    {rank dim : ℕ} (hexp : ExponentialBound F rank dim)
    (hdim : Nat.card D.I ≤ dim) (hp : 5 < residueChar F)
    (B : O.PointMeasures) (hgen : P.generators = Set.range B.value)
    (ho : ∀ j H, (originalRootList e b hr P (B.value j) H).Normalized.{w,t,m,l₁,l₂,l₃}
      (P.factors (B.value j) H) (fun R i => (P.J R.val H).r
        (P.induce R.val ((a i).onDist (B.value j)))) ((P.form H).r (B.value j)))
    (ht : ∀ j (H L : h.Interval), ⊥ < L → L ≤ H →
      ∃ (K : Type) (_ : Fintype K) (c : Basis K ℤ (lattice e σ L.roots)) (S : N.Stages a L c),
        Nonempty (S.IntervalPresentation.{u,v,w,s,t,x,y,f,g,m,l₁,l₂,l₃} O Q W.label B j H)) :
    UnitDescent.{u,v,t,w,s,m,l₁,l₂,l₃} (P.form ⊤) O (h.rootCoordinates e b hr).characters a ∧
    ∀ γ ∈ geometric A (classFilter p),
      Expansion (h.rootCoordinates e b hr).characters coordinateRadius
        (fun r => (P.form ⊤).r ((a r).onDist γ)) ((P.form ⊤).r γ) := by
  refine descent_of_intervals (N := N) W hu hv sep twist hexp hdim hp B hgen ho ?_
  intro j H L hL hH
  obtain ⟨K, _, c, S, ⟨T⟩⟩ := ht j H L hL hH
  exact ⟨K, inferInstance, c, S, ⟨T.tests (hv L)⟩⟩

end InvariantCut.InductionRows
end Langlands.Endoscopy.Weighted
