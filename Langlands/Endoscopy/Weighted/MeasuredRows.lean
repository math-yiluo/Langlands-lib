import Langlands.Endoscopy.Weighted.BasisDescent
import Langlands.Endoscopy.Weighted.MeasuredRoots
import Langlands.Endoscopy.Weighted.IntervalPresentation

/-! # Measured realizations of the original and induced rows -/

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


/-- Use a single measured form on the intermediate center. For each
source orbit, retain just the induced basis elements needed for detection. -/
structure Stages.MeasuredInduction (O : OrbitalSpace A p) (Q : ∀ R, OrbitalSpace (P.target R) (q R))
    (label : Torus F I → C → C) (B : O.PointMeasures) (H : h.Interval) where
  form : MeasuredForm (Q L) (P.J L H) F (L.cut.rootCoordinates e c hr).characters (upperRow e hr H) L
  d : O.RelevantOrbit → (K → ℤ) → ℝ
  roots : ∀ j, CentralizerRootData.{t,w,f,g} F
    ((h.fixedSpaces e).relative L)ᗮ (restrictIndex e b hr P L c (B.basicValue j) H)
    ((h.rootCoordinates e b hr).vec ∘ P.chars (B.basicValue j) H)
    (fun i => combine e c (fun k => (i.val k : ℝ))) (P.factors (B.basicValue j) H) (fun i => d j i.val)
  points : ∀ j, N.PointRows Q B (fun i => label i (O.π (representative j).val)) H
  motion : ∀ j, N.SliceMotions Q c label (O.π (representative j).val) H
  selected : O.RelevantOrbit → Set (Q L).RelevantOrbit
  selection : ∀ j, (N.term L).OnInducedOrbits F B (representative j) form.data.measures
    (form.data.measures.basicValue '' selected j)
  formulas : ∀ j k, k ∈ selected j → form.Presents.{t,v,w,s,m,l₁,l₂} k
    (inducedRootList e b hr P L c (B.basicValue j) H) (fun i => d j i.val)
    (fun R z => (P.J R.val H).r ((S.term R.val (mem_segment.mp R.prop).1).induce
      ((S.translate z).onDist (form.data.measures.basicValue k))))

/-- The forms at different upper endpoints on the original center use the
same basis distributions. Each induced interval has its own measured form. -/
structure MeasuredRows (N : InductionRows e b hr P p q) (O : OrbitalSpace A p)
    (Q : ∀ R, OrbitalSpace (P.target R) (q R)) (a : Torus F I → OrbitalTranslation A)
    (label : Torus F I → C → C) where
  unit : ∀ g, ‖(O.ω g : ℂ)‖ = 1
  units : ∀ R g, ‖((Q R).ω g : ℂ)‖ = 1
  B : O.PointMeasures
  generators : P.generators = Set.range B.basicValue
  form : ∀ H, MeasuredForm O (P.form H) F (h.rootCoordinates e b hr).characters (upperRow e hr H) ⊥
  basis : ∀ H j, (form H).data.measures.basicValue j = B.basicValue j
  formulas : ∀ H j, (form H).Presents.{t,v,w,s,m,l₁,l₂} j
    (originalRootList e b hr P (B.basicValue j) H) (P.factors (B.basicValue j) H)
    (fun R i => (P.J R.val H).r (P.induce R.val ((a i).onDist (B.basicValue j))))
  proper : ∀ H L : h.Interval, ⊥ < L → L ≤ H →
    ∃ (K : Type) (_ : Fintype K) (c : Basis K ℤ (lattice e σ L.roots)) (S : N.Stages a L c),
      Nonempty (S.MeasuredInduction.{t,v,w,s,x,y,f,g,m,l₁,l₂} O Q label B H)

variable [CharZero F] {label : Torus F I → C → C}

variable {S} in
def Stages.MeasuredInduction.tests {B : O.PointMeasures} {H : h.Interval}
    (U : S.MeasuredInduction.{t,v,w,s,x,y,f,g,m,l₁,l₂} O Q label B H)
    (hu : ∀ g, ‖((Q L).ω g : ℂ)‖ = 1)
    (hs : SeparatesConstants F (L.cut.rootCoordinates e c hr).characters) (j : O.RelevantOrbit) :
    S.IntervalTests.{t,v,w,s,t,x,y,t,f,g,m,t,l₁,l₂} O Q label B (representative j) H where
  d := U.d j
  roots := U.roots j
  pairs := (U.points j).interval L
  slices := (U.motion j).slices
  measures := U.form.data.measures
  test := by
    apply ((N.term L).detected_value_iff U.form.data.measures _ B (representative j)).mp
    intro f hf
    apply (U.selection j).detected hu f
    intro i hi hm
    apply hf i hi
    obtain ⟨k, hk, he⟩ := hm
    rw [← he]
    exact (U.formulas j k hk).normalized hs

namespace MeasuredRows
variable (U : MeasuredRows.{t,v,w,s,x,y,f,g,m,l₁,l₂,r} N O Q a label)
  (sep : LeviSeparationStatement.{w,t}) {rank dim : ℕ} (hexp : ExponentialBound F rank dim)
  (hdim : Nat.card D.I ≤ dim) (hp : 5 < residueChar F)

/-- Recover all the required unshifted values by normalization of the
measured sums, using separation for each center. -/
def intervals : BasisIntervals.{t,v,w,s,t,x,y,t,f,g,m,t,l₁,l₂,r} N O Q a label where
  unit := U.unit
  units := U.units
  B := U.B
  generators := U.generators
  original j H := by
    have hn := (U.formulas H j).normalized (separates e b hr sep hexp hdim hp)
    rw [U.basis H j] at hn
    exact hn
  induced j H L hl hh := by
    obtain ⟨K, _, c, S, ⟨T⟩⟩ := U.proper H L hl hh
    exact ⟨K, inferInstance, c, S, ⟨T.tests (U.units L) (separates e c hr sep hexp hdim hp) j⟩⟩

include U sep hexp hdim hp in
theorem descent {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] {Z : TwistedSpace G X} (W : Motion p a Z) (hl : W.label = label)
    (twist : TwistedRootRestrictionStatement.{t,w,f,g,0}) :
    UnitDescent.{t,v,t,w,s,m,t,l₁,l₂} (P.form ⊤) O (h.rootCoordinates e b hr).characters a ∧
    ∀ γ ∈ geometric A (classFilter p),
      Expansion (h.rootCoordinates e b hr).characters coordinateRadius
        (fun z => (P.form ⊤).r ((a z).onDist γ)) ((P.form ⊤).r γ) := by
  subst label
  let T := U.intervals sep hexp hdim hp
  exact descent_of_basic_intervals (N := N) (Q := Q) W T.unit T.units sep twist hexp hdim hp
    T.B T.generators T.original T.induced

end MeasuredRows
end InvariantCut.InductionRows
end Langlands.Endoscopy.Weighted
