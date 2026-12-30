import Langlands.Endoscopy.Weighted.ProjectedOrbit
import Langlands.Endoscopy.Weighted.MeasuredRows
import Langlands.Endoscopy.Weighted.MeasuredSelection
import Langlands.Endoscopy.Weighted.OrbitClassMotion

/-! # Descent from projected orbital formulas on the contributing orbits -/

noncomputable section
open Filter Topology Classical Module Langlands.Endoscopy.SimultaneousTransfer
open Langlands.CharZeroLocalField
namespace Langlands.Endoscopy.Weighted
open GMFamily LogGerm OrbitalGerm Unramified Nonstandard LeviRootRow BasisRestriction
universe t v w s x y f g m l₁ l₂ r
variable {A : Tests.{t,v}} {C : Type s} [TopologicalSpace C] {p : A.Index → C}
  {O : OrbitalSpace A p} {I : Type} [Fintype I]
  {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

namespace MeasuredForm
attribute [local instance] UnitVolume.haar MeasuredIntervals.finite
variable [T2Space C] [LocallyCompactSpace C] [TotallyDisconnectedSpace C]
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι] [SemilatticeSup ι] [OrderBot ι] {V : LeviSpaces ι E}
  {L H : ι} {T : LeviRootRow V H} {S : Finset (I → ℤ)} {J : Ordinary A}
  (D : MeasuredForm O J F S T L)
  {Ω : Type} [Fintype Ω] {X : Ω → E} {χ : Ω → I → ℤ}

/-- The coefficient comparison and the charts used to pass to the limit. -/
def RootCharts (k : O.RelevantOrbit) (r : T.RootList L S X χ) (c : Ω → ℝ) : Prop :=
  letI := D.topX
  letI := D.t2X
  letI := D.t2
  letI := D.lc
  letI := D.sc
  Nonempty (RootGrouping (D.data.x k) (D.data.χ k) (D.data.c k) X χ c) ∧
    ((D.data.orbit k).deformation r c).HasCharts.{t,m,w,t,l₁,l₂}

/-- The shifted orbital formula in the topology of the measured realization. -/
abbrev AtShift (k : O.RelevantOrbit) (R : segment L H) (a : Torus F I)
    {A' : Tests.{t,v}} (J' : Ordinary A') (η : Dist A') :=
  letI := D.t2
  letI := D.lc
  letI := D.sc
  (D.data.orbit k).ProjectedRow R a J' η

end MeasuredForm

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

/-- Formulas at a proper intermediate Levi. Only the orbits occurring with
nonzero coefficient in the induced distribution need be considered. -/
structure Stages.ProjectedInduction (O : OrbitalSpace A p) (Q : ∀ R, OrbitalSpace (P.target R) (q R))
    (label : Torus F I → C → C) (B : O.PointMeasures) (H : h.Interval)
    (hu : ∀ g, ‖((Q L).ω g : ℂ)‖ = 1) where
  form : MeasuredForm (Q L) (P.J L H) F (L.cut.rootCoordinates e c hr).characters (upperRow e hr H) L
  d : O.RelevantOrbit → (K → ℤ) → ℝ
  roots : ∀ j, CentralizerRootData.{t,w,f,g} F
    ((h.fixedSpaces e).relative L)ᗮ (restrictIndex e b hr P L c (B.basicValue j) H)
    ((h.rootCoordinates e b hr).vec ∘ P.chars (B.basicValue j) H)
    (fun i => combine e c (fun k => (i.val k : ℝ))) (P.factors (B.basicValue j) H) (fun i => d j i.val)
  motion : ∀ j, N.SliceMotions Q c label (O.π (representative j).val) H
  shift : ∀ z, (Q L).PointShift (S.translate z)
  charts : ∀ j k, k ∈ (N.term L).inducedSupport form.data.measures hu
      (B.localize (representative j)) →
    form.RootCharts.{t,v,w,s,m,l₁,l₂} k (inducedRootList e b hr P L c (B.basicValue j) H)
      (fun i => d j i.val)
  generic : ∀ j k, k ∈ (N.term L).inducedSupport form.data.measures hu
      (B.localize (representative j)) → ∀ R : segment L H,
    ∀ᶠ z in 𝓝[positions F (L.cut.rootCoordinates e c hr).characters] 1,
      ∃ (W : (S.term R.val (mem_segment.mp R.prop).1).EquisingularPoint (Q L) (Q R.val)
        ((shift z).point (representative k).val)
        ((S.translate z).onDist (form.data.measures.basicValue k))) (η : Dist (P.target R.val)),
        W.Represents η ∧ Nonempty (form.AtShift k R z (P.J R.val H) η)

/-- The upper test formula used with the face charts is also the input
to the limit on the original center. -/
structure ProjectedRows (N : InductionRows e b hr P p q) (O : OrbitalSpace A p)
    (Q : ∀ R, OrbitalSpace (P.target R) (q R)) (a : Torus F I → OrbitalTranslation A)
    (label : Torus F I → C → C) where
  unit : ∀ g, ‖(O.ω g : ℂ)‖ = 1
  units : ∀ R g, ‖((Q R).ω g : ℂ)‖ = 1
  B : O.PointMeasures
  generators : P.generators = Set.range B.basicValue
  form : ∀ H, MeasuredForm O (P.form H) F (h.rootCoordinates e b hr).characters (upperRow e hr H) ⊥
  basis : ∀ H j, (form H).data.measures.basicValue j = B.basicValue j
  shift : ∀ z, O.PointShift (a z)
  charts : ∀ H j, (form H).RootCharts.{t,v,w,s,m,l₁,l₂} j
    (originalRootList e b hr P (B.basicValue j) H) (P.factors (B.basicValue j) H)
  generic : ∀ H j, ∃ η : Torus F I → ∀ R, Dist (P.target R),
    ∀ R : segment ⊥ H, ∀ᶠ z in 𝓝[positions F (h.rootCoordinates e b hr).characters] 1,
      ∃ W : (N.term R.val).EquisingularPoint O (Q R.val) ((shift z).point (representative j).val)
        ((a z).onDist (B.basicValue j)), W.Represents (η z R.val) ∧
      ∃ U : (form H).AtShift j R z (P.J R.val H) (η z R.val),
        letI := (form H).t2
        letI := (form H).lc
        letI := (form H).sc
        ∀ B', B' ≤ R.val → U.Faces B' (P.J B') (η z B')
  proper : ∀ H L : h.Interval, ⊥ < L → L ≤ H →
    ∃ (K : Type) (_ : Fintype K) (c : Basis K ℤ (lattice e σ L.roots)) (S : N.Stages a L c),
      Nonempty (S.ProjectedInduction.{t,v,w,s,x,y,f,g,m,l₁,l₂} O Q label B H (units L))

variable {label : Torus F I → C → C}
  {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] {Z : TwistedSpace G X} {z : Torus F I →* G}
  {a' : Torus F I → OrbitalTranslation A}

namespace ProjectedRows
variable (U : ProjectedRows.{t,v,w,s,x,y,f,g,m,l₁,l₂,r} N O Q a label)

include U in
theorem moving (W : Motion p a' Z) (hz : W.z = z) (hl : W.label = label)
    (ht : ∀ r, (a r).test = (a' r).test) (j : O.RelevantOrbit) (H : h.Interval) :
    ∀ᶠ r in 𝓝[positions F (h.rootCoordinates e b hr).characters] 1,
      ∀ R B', B' ≤ R → R ≤ H →
        O.HasValues (label r (O.π (representative j).val)) {δ | (P.induce R δ, P.induce B' δ) ∈
          orbitRows (h.fixedSpaces e) B' H R (P.J R H) (P.J B')} := by
  subst label
  apply eventually_all.mpr
  intro R
  apply eventually_all.mpr
  intro B'
  by_cases hle : B' ≤ R ∧ R ≤ H
  · apply Eventually.mono _ (fun r hh _ _ => W.hasValues hz U.B (U.shift r) (ht r) (representative j) hh)
    apply (O.finite_fiberOrbits (O.π (representative j).val)).eventually_all.mpr
    intro k _
    obtain ⟨η, he⟩ := U.generic H k
    filter_upwards [he ⟨R, mem_segment.mpr ⟨bot_le, hle.2⟩⟩,
      he ⟨B', mem_segment.mpr ⟨bot_le, hle.1.trans hle.2⟩⟩] with r hR hB
    obtain ⟨E, hE, D, hd⟩ := hR
    obtain ⟨E', hE', _⟩ := hB
    rw [N.agree, N.agree, E.induce_eq hE, E'.induce_eq hE']
    let := (U.form H).t2
    let := (U.form H).lc
    let := (U.form H).sc
    exact D.pair (hd B' hle.1)
  · exact Eventually.of_forall fun _ h₁ h₂ => (hle ⟨h₁, h₂⟩).elim

theorem presents (j : O.RelevantOrbit) (H : h.Interval) :
    (U.form H).Presents.{t,v,w,s,m,l₁,l₂} j
      (originalRootList e b hr P (U.B.basicValue j) H) (P.factors (U.B.basicValue j) H)
      (fun R z => (P.J R.val H).r (P.induce R.val ((a z).onDist (U.B.basicValue j)))) := by
  refine ⟨(U.charts H j).1, (U.charts H j).2, ?_⟩
  obtain ⟨η, he⟩ := U.generic H j
  intro R
  filter_upwards [he R] with z hz
  obtain ⟨W, hw, D, _⟩ := hz
  rw [N.agree, W.induce_eq hw]
  let := (U.form H).t2
  let := (U.form H).lc
  let := (U.form H).sc
  exact D.ordinaryAt

end ProjectedRows

variable [CharZero F]

variable {S} in
def Stages.ProjectedInduction.tests {B : O.PointMeasures} {H : h.Interval}
    {hu : ∀ g, ‖((Q L).ω g : ℂ)‖ = 1}
    (U : S.ProjectedInduction.{t,v,w,s,x,y,f,g,m,l₁,l₂} O Q label B H hu)
    (hs : SeparatesConstants F (L.cut.rootCoordinates e c hr).characters)
    (j : O.RelevantOrbit)
    (pairs : ∀ᶠ r in 𝓝[positions F (h.rootCoordinates e b hr).characters] 1,
      ∀ R B', B' ≤ R → R ≤ H →
        O.HasValues (label r (O.π (representative j).val)) {δ | (P.induce R δ, P.induce B' δ) ∈
          orbitRows (h.fixedSpaces e) B' H R (P.J R H) (P.J B')}) :
    S.IntervalTests.{t,v,w,s,t,x,y,t,f,g,m,t,l₁,l₂} O Q label B (representative j) H where
  d := U.d j
  roots := U.roots j
  pairs := pairs.mono fun _ hpair R B' hR hd =>
    hpair R B' (((h.fixedSpaces e).d_ne_zero_iff R L B').mp hd).2.1 hR
  slices := (U.motion j).slices
  measures := U.form.data.measures
  test := by
    apply ((N.term L).detected_value_iff U.form.data.measures _ B (representative j)).mp
    apply (N.term L).detected_of_support U.form.data.measures hu (B.localize (representative j))
    intro k hk
    have hp : U.form.Presents.{t,v,w,s,m,l₁,l₂} k
        (inducedRootList e b hr P L c (B.basicValue j) H) (fun i => U.d j i.val)
        (fun R z => (P.J R.val H).r ((S.term R.val (mem_segment.mp R.prop).1).induce
          ((S.translate z).onDist (U.form.data.measures.basicValue k)))) := by
      refine ⟨(U.charts j k hk).1, (U.charts j k hk).2, ?_⟩
      intro R
      filter_upwards [U.generic j k hk R] with z hz
      obtain ⟨W, η, hw, ⟨D⟩⟩ := hz
      rw [W.induce_eq hw]
      let := U.form.t2
      let := U.form.lc
      let := U.form.sc
      exact D.ordinaryAt
    exact hp.normalized hs

namespace ProjectedRows
variable (U : ProjectedRows.{t,v,w,s,x,y,f,g,m,l₁,l₂,r} N O Q a label)
  (sep : LeviSeparationStatement.{w,t}) {rank dim : ℕ} (hexp : ExponentialBound F rank dim)
  (hdim : Nat.card D.I ≤ dim) (hp : 5 < residueChar F)

def intervals (W : Motion p a' Z) (hz : W.z = z) (hl : W.label = label)
    (ht : ∀ r, (a r).test = (a' r).test) :
    BasisIntervals.{t,v,w,s,t,x,y,t,f,g,m,t,l₁,l₂,r} N O Q a label where
  unit := U.unit
  units := U.units
  B := U.B
  generators := U.generators
  original j H := by
    have hn := (U.presents j H).normalized (separates e b hr sep hexp hdim hp)
    rw [U.basis H j] at hn
    exact hn
  induced j H L hL hh := by
    obtain ⟨K, _, c, S, ⟨T⟩⟩ := U.proper H L hL hh
    exact ⟨K, inferInstance, c, S,
      ⟨T.tests (separates e c hr sep hexp hdim hp) j (U.moving W hz hl ht j H)⟩⟩

include U sep hexp hdim hp in
theorem descent (W : Motion p a Z) (hz : W.z = z) (hl : W.label = label)
    (twist : TwistedRootRestrictionStatement.{t,w,f,g,0}) :
    UnitDescent.{t,v,t,w,s,m,t,l₁,l₂} (P.form ⊤) O (h.rootCoordinates e b hr).characters a ∧
    ∀ γ ∈ geometric A (classFilter p),
      Expansion (h.rootCoordinates e b hr).characters coordinateRadius
        (fun z => (P.form ⊤).r ((a z).onDist γ)) ((P.form ⊤).r γ) := by
  subst label
  let T := U.intervals sep hexp hdim hp W hz rfl (fun _ => rfl)
  exact descent_of_basic_intervals (N := N) (Q := Q) W T.unit T.units sep twist hexp hdim hp
    T.B T.generators T.original T.induced

include U sep hexp hdim hp in
theorem chartDescent {G X : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] {Z : TwistedSpace G X} {z : Torus F I →* G}
    {d : Chart A X} {R : Ordinary A} (ambient : P.form ⊤ = R)
    (pull : ∀ r f, d.fn ((a r).test f) = d.fn f ∘ Z.left (z r))
    (W : Motion p a' Z) (hz : W.z = z) (hl : W.label = label) (hc : W.chart = d)
    (twist : TwistedRootRestrictionStatement.{t,w,f,g,0}) :
    ChartDescent.{t,v,t,w,s,m,t,l₁,l₂} R O (h.rootCoordinates e b hr).characters d Z z := by
  have ht (r : Torus F I) : (a r).test = (a' r).test := by
    refine LinearMap.ext fun f => d.inj ((pull r f).trans ?_)
    rw [← hc, W.pull, hz]
  exact (U.intervals sep hexp hdim hp W hz hl ht).chartDescent sep twist hexp hdim hp
    ambient pull W hz hl hc

end ProjectedRows
end InvariantCut.InductionRows
end Langlands.Endoscopy.Weighted
