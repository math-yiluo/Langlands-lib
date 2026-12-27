import Langlands.Endoscopy.Weighted.IntervalRoots
import Langlands.Endoscopy.Weighted.IntervalNormalization
import Langlands.Endoscopy.Weighted.IntervalFactors

/-! # The ordinary germ from the unit integrals on both Levi intervals -/

noncomputable section
open Filter Topology Classical Module Langlands.Endoscopy.SimultaneousTransfer
open scoped RealInnerProductSpace
namespace Langlands.Endoscopy.Weighted
open GMFamily LogGerm OrbitalGerm Unramified BasisRestriction LeviRootRow
open Langlands.CharZeroLocalField
universe u v w s t x y l f g m l₁ l₂ l₃

namespace LeviRootRow.RootList
variable {ι : Type} [Fintype ι] [SemilatticeSup ι] [OrderBot ι]
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : LeviSpaces ι E} {H L : ι} {T : LeviRootRow A H}
  {Ω I : Type} [Fintype Ω] [Fintype I] {S : Finset (I → ℤ)} {x : Ω → E} {χ : Ω → I → ℤ}
  {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The unshifted form uses the limit of the ordinary signed sum. -/
def Normalized (r : T.RootList L S x χ) (c : Ω → ℝ) (J : ↥(segment L H) → Torus F I → ℂ)
    (u : ℂ) : Prop := r.OnOrbit.{t,m,w,l₁,l₂,l₃} c J ∧
  u = limUnder (𝓝[positions F S] 1) (intervalSum A x χ c J)

theorem Normalized.moving [CharZero F] {r : T.RootList L S x χ} {c : Ω → ℝ}
    {J : ↥(segment L H) → Torus F I → ℂ} {u : ℂ}
    (h : r.Normalized.{w,t,m,l₁,l₂,l₃} c J u)
    (joins : ∀ i j, A.flat (i ⊔ j) = A.flat i ⊓ A.flat j) (hS : SeparatesConstants F S) :
    T.MovingValues.{t,m,w,l₁,l₂,l₃,w} L S x χ c J u := by
  rw [h.2]
  exact (h.1.normalization joins hS).2

end LeviRootRow.RootList

namespace InvariantCut.InductionRows
open Nonstandard Characters
variable {Γ : Type*} [Group Γ] {D : BasedDatum.{0,x,y}} {σ : Γ →* D.datum.Aut}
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

/-- Points on the second center admitting the ordinary integral formulas
with the restricted list from `H`. -/
def Stages.intervalPoints (γ : Dist A) (H : h.Interval) (d : (K → ℤ) → ℝ) :
    Set (Dist (P.target L)) :=
  {η | (inducedRootList e b hr P L c γ H).Normalized.{w,t,m,l₁,l₂,l₃}
    (fun j => d j.val) (fun R i => (P.J R.val H).r
      ((S.term R.val (mem_segment.mp R.prop).1).induce ((S.translate i).onDist η))) ((P.J L H).r η)}

/-- Root comparison is needed only for the upper endpoint. Point detection
is stated on tests before passing to the orbital quotients. -/
structure Stages.IntervalTests (O : OrbitalSpace A p) (Q : ∀ R, OrbitalSpace (P.target R) (q R))
    (label : Torus F I → C → C) (B : O.PointMeasures) (j : O.Relevant) (H : h.Interval) where
  d : (K → ℤ) → ℝ
  roots : CentralizerRootData.{t,w,f,g} F
    ((h.fixedSpaces e).relative L)ᗮ (restrictIndex e b hr P L c (B.value j) H)
    ((h.rootCoordinates e b hr).vec ∘ P.chars (B.value j) H)
    (fun i => combine e c (fun k => (i.val k : ℝ))) (P.factors (B.value j) H) (fun i => d i.val)
  pairs : ∀ᶠ i in 𝓝[positions F (h.rootCoordinates e b hr).characters] 1,
    ∀ R B', R ≤ H → (h.fixedSpaces e).d R L B' ≠ 0 →
    O.HasValues (label i (O.π j.val)) {δ | (P.induce R δ, P.induce B' δ) ∈
      orbitRows (h.fixedSpaces e) B' H R (P.J R H) (P.J B')}
  slices : ∀ᶠ i in 𝓝[positions F (L.cut.rootCoordinates e c hr).characters] 1,
    ∀ R, L ≤ R → R ≤ H → ∃ D : LeviSlices.{u,v,s,w} (P.J R H) (Q R),
      D.UnitData.{u,v,t,w,l,s} F ((N.term R).classes (label (torusMap (matrix e L b c) i) (O.π j.val)))
  measures : (Q L).PointMeasures
  test : ∀ f, (∀ i : (Q L).Relevant, (Q L).π i.val = (N.term L).classes (O.π j.val) →
    measures.value i ∈ S.intervalPoints.{u,v,w,s,t,x,y,m,l₁,l₂,l₃} (B.value j) H d →
    (measures.measure i).value f = 0) →
    ∀ g, O.test g = (N.term L).onTests ((Q L).test f) → (B.measure j).value g = 0

variable [CharZero F] [T2Space C] [LocallyCompactSpace C] [TotallyDisconnectedSpace C]
  [∀ R, T2Space (Y R)] [∀ R, LocallyCompactSpace (Y R)] [∀ R, TotallyDisconnectedSpace (Y R)]
  (W : OrbitalTranslation.Motion p a Z) (hu : ∀ g, ‖(O.ω g : ℂ)‖ = 1)
  (hv : ∀ R g, ‖((Q R).ω g : ℂ)‖ = 1) (sep : LeviSeparationStatement.{w,t})
  (twist : TwistedRootRestrictionStatement.{t,w,f,g,0})
  {rank dim : ℕ} (hexp : ExponentialBound F rank dim)
  (hdim : Nat.card D.I ≤ dim) (hp : 5 < residueChar F)

include hu hv sep twist hexp hdim hp in
theorem Stages.induced_of_intervals {B : O.PointMeasures} {j : O.Relevant} {H : h.Interval}
    (T : S.IntervalTests.{u,v,w,s,t,x,y,l,f,g,m,l₁,l₂,l₃} O Q W.label B j H) :
    P.flatData.InducedOrbits.{u,v,t,s,w,m,l₁,l₂,l₃} (fun i => (a i).onDist) (B.value j) H L := by
  let γ := B.value j
  have hg := B.localize j
  have hs : SeparatesConstants F (L.cut.rootCoordinates e c hr).characters :=
    separates e c hr sep hexp hdim hp
  have hd : (N.term L).Detected T.measures (O.π j.val) γ
      (S.intervalPoints.{u,v,w,s,t,x,y,m,l₁,l₂,l₃} γ H T.d) :=
    ((N.term L).detected_value_iff T.measures _ B j).mpr T.test
  obtain ⟨J, hη, htr, hup⟩ := S.center_of_detected hd
  let Y' := J.family sep hexp hdim hp
  let D' := J.restrictedRoots sep hexp hdim hp T.d
  refine ⟨?_, Y', fun R => (D' R).induced, ?_, ?_, ?_, ?_⟩
  · filter_upwards [T.pairs] with i hi R B' hR hD
    exact pair_shift W O hu hg i (hi R B' hR hD)
  · intro R hl hR
    let C' := h.rootCoordinates e b hr
    refine ⟨⟨P.InLevi γ R, (D' R).Ω',
      C'.vec ∘ P.chars γ R, (D' R).y, (D' R).q, P.factors γ R, (D' R).d,
      P.chars γ R, (D' R).ψ, C'.hasFlats L R (P.chars γ R)
        (fun i => Finset.mem_filter.mpr ⟨P.mem γ i.val, i.prop⟩),
      (D' R).project, (D' R).restrict, ?_, ?_, ⟨(D' R).permitted, fun _ => rfl⟩⟩⟩
    · intro i
      refine (factors_of_upper e b hr P L c γ twist T.roots hl hR i).trans ?_
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext k
      simp only [Finset.mem_filter]
      rfl
    · exact fun B' hD => ⟨C'.permitted B' (P.chars γ R) (fun i => P.mem γ i.val),
        fun a => P.original (((h.fixedSpaces e).d_ne_zero_iff R L B').mp hD).2.1 a⟩
  · exact fun R _ _ B' hD _ => partner_characters e b hr P Y' c rfl rfl R B' hD
  · filter_upwards [T.slices] with i hi R hL hR
    obtain ⟨D, hD⟩ := hi R hL hR
    exact sliced (N := N) W (hv R) D hg _ hD
  · intro i
    have hm : J.η i ∈ S.movingPoints.{u,v,w,s,t,x,y,m,l₁,l₂,l₃} γ (upperRow e hr H) T.d := by
      have hn := hη i
      simp only [Stages.intervalPoints, Set.mem_ofPred_eq] at hn
      exact hn.moving (h.fixedSpaces_sup e) hs
    have hp' := S.movingPoints_subset hm
    let U := Finset.univ.filter (fun R => L ≤ R ∧ R ≤ H)
    let J' := fun R b => (P.J R H).r (J.up R (J.translate b (J.η i)))
    let k := fun R => (D' R).induced.value (F := F)
    have he : (fun R : U => J' R.val) = fun (R : U) b => (P.J R.val H).r
        ((S.term R.val (Finset.mem_filter.mp R.property).2.1).induce
          ((S.translate b).onDist (J.η i))) := by
      funext R b
      dsimp only [J']
      rw [hup _ (Finset.mem_filter.mp R.property).2.1, htr]
    have hp'' : ((fun R : U => J' R.val), (P.J L H).r (J.η i)) ∈
        unitIntegralPairs.{t,m,w,l₁,l₂,l₃} (L.cut.rootCoordinates e c hr).characters
          (fun R : U => k R.val) := by
      rw [he]
      simp only [k, D', J.coefficient_eq sep hexp hdim hp T.d]
      exact hp'
    obtain ⟨hspan, hlim⟩ := (mem_span_unitIntegralPairs_iff hs).mp (Submodule.subset_span hp'')
    refine ⟨hspan, hlim.trans ?_⟩
    congr 1
    funext b
    exact (Finset.sum_subtype U (fun _ => Iff.rfl) (fun R => k R b * J' R b)).symm

variable [∀ R, TopologicalSpace (P.target R).Index]

include hu hv sep twist hexp hdim hp in
theorem descent_of_intervals (B : O.PointMeasures) (hgen : P.generators = Set.range B.value)
    (ho : ∀ j H, (originalRootList e b hr P (B.value j) H).Normalized.{w,t,m,l₁,l₂,l₃}
      (P.factors (B.value j) H) (fun R i => (P.J R.val H).r
        (P.induce R.val ((a i).onDist (B.value j)))) ((P.form H).r (B.value j)))
    (ht : ∀ j (H L : h.Interval), ⊥ < L → L ≤ H →
      ∃ (K : Type) (_ : Fintype K) (c : Basis K ℤ (lattice e σ L.roots)) (S : N.Stages a L c),
        Nonempty (S.IntervalTests.{u,v,w,s,t,x,y,l,f,g,m,l₁,l₂,l₃} O Q W.label B j H)) :
    UnitDescent.{u,v,t,w,s,m,l₁,l₂,l₃} (P.form ⊤) O (h.rootCoordinates e b hr).characters a ∧
    ∀ γ ∈ geometric A (classFilter p),
      Expansion (h.rootCoordinates e b hr).characters coordinateRadius
        (fun r => (P.form ⊤).r ((a r).onDist γ)) ((P.form ⊤).r γ) := by
  have hs : SeparatesConstants F (h.rootCoordinates e b hr).characters :=
    separates e b hr sep hexp hdim hp
  refine P.descent.descent_of_points a P.flatData B W hu hs hgen ?_ ?_
  · intro j H
    exact P.original_of_moving (T := upperRow e hr H) ((ho j H).moving (h.fixedSpaces_sup e) hs)
  · intro j H l
    obtain ⟨K, _, c, S, ⟨T⟩⟩ := ht j H l.val l.property.1 l.property.2
    exact S.induced_of_intervals W hu hv sep twist hexp hdim hp T

end InvariantCut.InductionRows
end Langlands.Endoscopy.Weighted
