import Langlands.Endoscopy.Weighted.ShiftedIntegrals
import Langlands.Endoscopy.Weighted.IntervalPresentation
import Langlands.Endoscopy.Weighted.IntervalCharts

/-! # Building both Levi intervals from general-position integrals -/

noncomputable section
open Filter Topology Classical Module Langlands.Endoscopy.SimultaneousTransfer
open Langlands.CharZeroLocalField
namespace Langlands.Endoscopy.Weighted
open GMFamily LogGerm OrbitalGerm Unramified Nonstandard LeviRootRow BasisRestriction
universe u v w s t x y f g m l₁ l₂ l₃ r
variable {A : Tests.{u,v}} {C : Type s} [TopologicalSpace C] {p : A.Index → C}
  {O : OrbitalSpace A p} {I : Type} [Fintype I]
  {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

namespace ShiftedIntegrals
variable {ι : Type} [Fintype ι] [SemilatticeSup ι] [OrderBot ι]
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {E : LeviSpaces ι V} {L H : ι} {T : LeviRootRow E H}
  {Ω : Type} [Fintype Ω] {S : Finset (I → ℤ)} {v : Ω → V} {χ : Ω → I → ℤ}
  {P : Ordinary A}

/-- Check the prescribed signed coefficients and the two generic formulas
directly at the point used in the parabolic presentation. -/
def OnMeasure (D : ShiftedIntegrals O P.G P.X F I L H) (B : O.PointMeasures) (i : O.Relevant)
    (r : T.RootList L S v χ) (c : Ω → ℝ) (J : ↥(segment L H) → Torus F I → ℂ) : Prop :=
  (∀ R a, D.coefficient (orbitIndex i) R a =
    onFlat (E.relative R.val ⊓ (E.relative L)ᗮ) v (weight χ c a)) ∧
  r.CommonOrbit.{w,t,m,l₁,l₂,l₃} c J
    (fun R a => D.integral R a P.measure.μ (P.coset.indicator fun _ => 1) (B.value i))

theorem OnMeasure.normalized [T2Space C] [LocallyCompactSpace C] [TotallyDisconnectedSpace C]
    [CharZero F] {D : ShiftedIntegrals O P.G P.X F I L H} {B M : O.PointMeasures} {i : O.Relevant}
    {r : T.RootList L S v χ} {c : Ω → ℝ} {J : ↥(segment L H) → Torus F I → ℂ}
    (h : OnMeasure.{u,v,w,s,t,m,l₁,l₂,l₃} (P := P) D B i r c J)
    (hb : Builds (P := P) M D S) (hu : ∀ g, ‖(O.ω g : ℂ)‖ = 1)
    (joins : ∀ i j, E.flat (i ⊔ j) = E.flat i ⊓ E.flat j) (hS : SeparatesConstants F S) :
    r.Normalized.{w,t,m,l₁,l₂,l₃} c J (P.r (B.value i)) :=
  (AtPoint.of_value (P := P) (D' := D) (M := M) B i hu h.1 h.2).normalized hb joins hS

end ShiftedIntegrals

namespace InvariantCut.InductionRows
open Characters ShiftedIntegrals OrbitalTranslation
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

/-- One family of integrals and one construction of the form on `L`
for all the source points. The root restriction depends on the source. -/
structure Stages.InducedLimits (O : OrbitalSpace A p) (Q : ∀ R, OrbitalSpace (P.target R) (q R))
    (label : Torus F I → C → C) (B : O.PointMeasures) (H : h.Interval) where
  integrals : ShiftedIntegrals (Q L) (P.J L H).G (P.J L H).X F K L H
  basisMeasures : (Q L).PointMeasures
  builds : Builds (P := P.J L H) basisMeasures integrals (L.cut.rootCoordinates e c hr).characters
  d : O.Relevant → (K → ℤ) → ℝ
  roots : ∀ j, CentralizerRootData.{t,w,f,g} F
    ((h.fixedSpaces e).relative L)ᗮ (restrictIndex e b hr P L c (B.value j) H)
    ((h.rootCoordinates e b hr).vec ∘ P.chars (B.value j) H)
    (fun i => combine e c (fun k => (i.val k : ℝ))) (P.factors (B.value j) H) (fun i => d j i.val)
  points : ∀ j : O.Relevant, N.PointRows Q B (fun i => label i (O.π j.val)) H
  motion : ∀ j : O.Relevant, N.SliceMotions Q c label (O.π j.val) H
  measures : O.Relevant → (Q L).PointMeasures
  selection : ∀ j, (N.term L).OnInducedOrbits F B j (measures j)
    {η | ∃ i, η = (measures j).value i ∧
      OnMeasure.{u,v,w,s,t,m,l₁,l₂,l₃} (P := P.J L H) integrals (measures j) i
        (inducedRootList e b hr P L c (B.value j) H) (fun k => d j k.val)
        (fun R z => (P.J R.val H).r ((S.term R.val (mem_segment.mp R.prop).1).induce
          ((S.translate z).onDist ((measures j).value i))))}

/-- The original center and all its proper induced intervals, before
any unshifted point values have been identified with limits. -/
structure IntervalLimits (N : InductionRows e b hr P p q) (O : OrbitalSpace A p)
    (Q : ∀ R, OrbitalSpace (P.target R) (q R)) (a : Torus F I → OrbitalTranslation A)
    (label : Torus F I → C → C) where
  unit : ∀ g, ‖(O.ω g : ℂ)‖ = 1
  units : ∀ R g, ‖((Q R).ω g : ℂ)‖ = 1
  B : O.PointMeasures
  generators : P.generators = Set.range B.value
  integrals : ∀ H, ShiftedIntegrals O (P.form H).G (P.form H).X F I ⊥ H
  builds : ∀ H, Builds (P := P.form H) B (integrals H) (h.rootCoordinates e b hr).characters
  formulas : ∀ j H, OnMeasure.{u,v,w,s,t,m,l₁,l₂,l₃} (P := P.form H) (integrals H) B j
    (originalRootList e b hr P (B.value j) H) (P.factors (B.value j) H)
    (fun R i => (P.J R.val H).r (P.induce R.val ((a i).onDist (B.value j))))
  proper : ∀ H L : h.Interval, ⊥ < L → L ≤ H →
    ∃ (K : Type) (_ : Fintype K) (c : Basis K ℤ (lattice e σ L.roots)) (S : N.Stages a L c),
      Nonempty (S.InducedLimits.{u,v,w,s,t,x,y,f,g,m,l₁,l₂,l₃} O Q label B H)

variable [CharZero F] {label : Torus F I → C → C}

variable {S} in
def Stages.InducedLimits.tests {B : O.PointMeasures} {H : h.Interval}
    (U : S.InducedLimits.{u,v,w,s,t,x,y,f,g,m,l₁,l₂,l₃} O Q label B H)
    (hu : ∀ g, ‖((Q L).ω g : ℂ)‖ = 1)
    (hs : SeparatesConstants F (L.cut.rootCoordinates e c hr).characters) (j : O.Relevant) :
    S.IntervalTests.{u,v,w,s,t,x,y,t,f,g,m,l₁,l₂,l₃} O Q label B j H where
  d := U.d j
  roots := U.roots j
  pairs := (U.points j).interval L
  slices := (U.motion j).slices
  measures := U.measures j
  test := by
    apply ((N.term L).detected_value_iff (U.measures j) _ B j).mp
    intro f hf
    apply (U.selection j).detected hu f
    intro i hi hm
    apply hf i hi
    obtain ⟨k, hk, hc⟩ := hm
    rw [hk]
    exact hc.normalized U.builds hu (h.fixedSpaces_sup e) hs

namespace IntervalLimits
variable (U : IntervalLimits.{u,v,w,s,t,x,y,f,g,m,l₁,l₂,l₃,r} N O Q a label)
  (sep : LeviSeparationStatement.{w,t}) {rank dim : ℕ} (hexp : ExponentialBound F rank dim)
  (hdim : Nat.card D.I ≤ dim) (hp : 5 < residueChar F)

include sep hexp hdim hp in
theorem original (j : O.Relevant) (H : h.Interval) :
    (originalRootList e b hr P (U.B.value j) H).Normalized.{w,t,m,l₁,l₂,l₃}
      (P.factors (U.B.value j) H) (fun R i => (P.J R.val H).r
        (P.induce R.val ((a i).onDist (U.B.value j)))) ((P.form H).r (U.B.value j)) :=
  (U.formulas j H).normalized (U.builds H) U.unit (h.fixedSpaces_sup e)
    (separates e b hr sep hexp hdim hp)

include sep hexp hdim hp in
theorem induced (j : O.Relevant) (H L : h.Interval) (hl : ⊥ < L) (hh : L ≤ H) :
    ∃ (K : Type) (_ : Fintype K) (c : Basis K ℤ (lattice e σ L.roots)) (S : N.Stages a L c),
      Nonempty (S.IntervalTests.{u,v,w,s,t,x,y,t,f,g,m,l₁,l₂,l₃} O Q label U.B j H) := by
  obtain ⟨K, _, c, S, ⟨T⟩⟩ := U.proper H L hl hh
  exact ⟨K, inferInstance, c, S, ⟨T.tests (U.units L) (separates e c hr sep hexp hdim hp) j⟩⟩

include U sep hexp hdim hp in
theorem descent {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] {Z : TwistedSpace G X} (W : Motion p a Z) (hl : W.label = label)
    (twist : TwistedRootRestrictionStatement.{t,w,f,g,0}) :
    UnitDescent.{u,v,t,w,s,m,l₁,l₂,l₃} (P.form ⊤) O (h.rootCoordinates e b hr).characters a ∧
    ∀ γ ∈ geometric A (classFilter p),
      Expansion (h.rootCoordinates e b hr).characters coordinateRadius
        (fun z => (P.form ⊤).r ((a z).onDist γ)) ((P.form ⊤).r γ) := by
  subst label
  exact descent_of_intervals (N := N) (Q := Q) W U.unit U.units sep twist hexp hdim hp
    U.B U.generators (U.original sep hexp hdim hp) (U.induced sep hexp hdim hp)

/-- Specialize to the test chart and central homomorphism used in the
comparison with endoscopic transfer. -/
def chart {G X : Type u} [Group G] {Z : TwistedSpace G X} {z : Torus F I →* G}
    {d : Chart A X} {R : Ordinary A} {J : Finset (I → ℤ)}
    (within : (h.rootCoordinates e b hr).characters ⊆ J)
    (ambient : P.form ⊤ = R) (pull : ∀ i f, d.fn ((a i).test f) = d.fn f ∘ Z.left (z i)) :
    IntervalChart.{u,v,t,w,t,s,m,l₁,l₂,l₃,f,g,r,x,y} R O dim J d Z z label where
  Γ := Γ
  D := D
  σ := σ
  V := V
  E := e
  M := M
  h := h
  b := b
  hr := hr
  bound := hdim
  within := within
  row := P
  ambient := ambient
  Y := Y
  q := q
  N := N
  Q := Q
  unit := U.unit
  units := U.units
  B := U.B
  generators := U.generators
  a := a
  pull := pull
  original := U.original sep hexp hdim hp
  induced := U.induced sep hexp hdim hp

end IntervalLimits
end InvariantCut.InductionRows
end Langlands.Endoscopy.Weighted
