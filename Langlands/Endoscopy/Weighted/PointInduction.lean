import Langlands.Endoscopy.Weighted.PointDetection
import Langlands.Endoscopy.Weighted.InducedUnitValues

/-! # The ordinary germ from selected orbital integrals on the Levi centers -/

noncomputable section
open Filter Topology Classical Module Langlands.Endoscopy.SimultaneousTransfer
open scoped RealInnerProductSpace
namespace Langlands.Endoscopy.Weighted.InvariantCut.InductionRows
open Nonstandard GMFamily LogGerm OrbitalGerm Unramified Characters BasisRestriction
open Langlands.CharZeroLocalField
universe u v w s t x y l f g m l₁ l₂ l₃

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

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include S in
theorem Stages.center_of_detected [T2Space (Y L)] [LocallyCompactSpace (Y L)]
    [TotallyDisconnectedSpace (Y L)] {Q : OrbitalSpace (P.target L) (q L)}
    {B : Q.PointMeasures} {x : C} {γ : Dist A} {U : Set (Dist (P.target L))}
    (ht : (N.term L).Detected B x γ U) :
    ∃ J : CenterInduction e b hr P (fun i => (a i).onDist) γ L c,
      (∀ i, J.η i ∈ U) ∧ (∀ k, J.translate k = (S.translate k).onDist) ∧
      ∀ R (hR : L ≤ R), J.up R = (S.term R hR).induce := by
  obtain ⟨n, j, d, hj, he⟩ := (N.term L).expansion B x γ U ht
  let J : CenterInduction e b hr P (fun i => (a i).onDist) γ L c := {
    translate := fun k => (S.translate k).onDist
    commute := by
      intro k
      rw [N.agree]
      exact (N.term L).commute _ _ (N.term L).regular (S.move k) γ
    induce := fun R hR => (S.term R hR).induce
    transitive := by
      intro R hR
      rw [N.agree, N.agree]
      exact (N.term L).transitive _ _ (N.term R).regular (S.stages R hR)
    n := n
    η := B.value ∘ j
    scalar := d
    decompose := by rw [N.agree]; exact he }
  refine ⟨J, fun i => (hj i).2, fun _ => rfl, fun R hR => ?_⟩
  rw [CenterInduction.up, dite_eq_left hR]

variable {O : OrbitalSpace A p} {Q : ∀ R, OrbitalSpace (P.target R) (q R)}
  {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] {Z : TwistedSpace G X}

/-- Point integrals and root data on one interval. Only target points
needed to detect the specified constant term have to qualify. -/
structure Stages.PointTests (O : OrbitalSpace A p) (Q : ∀ R, OrbitalSpace (P.target R) (q R))
    (label : Torus F I → C → C) (x : C) (γ : Dist A) (H : h.Interval) where
  d : (K → ℤ) → ℝ
  roots : ∀ R, L ≤ R → R ≤ H → CentralizerRootData.{t,w,f,g} F
    ((h.fixedSpaces e).relative L)ᗮ (restrictIndex e b hr P L c γ R)
    ((h.rootCoordinates e b hr).vec ∘ P.chars γ R)
    (fun j => combine e c (fun i => (j.val i : ℝ))) (P.factors γ R) (fun j => d j.val)
  pairs : ∀ᶠ i in 𝓝[positions F (h.rootCoordinates e b hr).characters] 1,
    ∀ R B, R ≤ H → (h.fixedSpaces e).d R L B ≠ 0 →
    O.HasValues (label i x) {δ | (P.induce R δ, P.induce B δ) ∈
      orbitRows (h.fixedSpaces e) B H R (P.J R H) (P.J B)}
  slices : ∀ᶠ i in 𝓝[positions F (L.cut.rootCoordinates e c hr).characters] 1,
    ∀ R, L ≤ R → R ≤ H → ∃ D : LeviSlices.{u,v,s,w} (P.J R H) (Q R),
      D.UnitData.{u,v,t,w,l,s} F ((N.term R).classes (label (torusMap (matrix e L b c) i) x))
  measures : (Q L).PointMeasures
  detected : (N.term L).Detected measures x γ
    (S.pointValues.{u,v,w,s,t,x,y,s,m,l₁,l₂,l₃} H (fun R => smallerCoefficient e b hr P L c γ R d))

variable [CharZero F] [T2Space C] [LocallyCompactSpace C] [TotallyDisconnectedSpace C]
  [∀ R, T2Space (Y R)] [∀ R, LocallyCompactSpace (Y R)] [∀ R, TotallyDisconnectedSpace (Y R)]
  (W : OrbitalTranslation.Motion p a Z) (hu : ∀ g, ‖(O.ω g : ℂ)‖ = 1)
  (hv : ∀ R g, ‖((Q R).ω g : ℂ)‖ = 1) (sep : LeviSeparationStatement.{w,t})
  (twist : TwistedRootRestrictionStatement.{t,w,f,g,0})
  {rank dim : ℕ} (hexp : ExponentialBound F rank dim)
  (hdim : Nat.card D.I ≤ dim) (hp : 5 < residueChar F)

include hu hv sep twist hexp hdim hp in
theorem Stages.induced_of_tests {x : C} {γ : Dist A} (hg : γ ∈ geometricAt A (classFilter p x))
    {H : h.Interval} (T : S.PointTests.{u,v,w,s,t,x,y,l,f,g,m,l₁,l₂,l₃} O Q W.label x γ H) :
    P.flatData.InducedOrbits.{u,v,t,s,w,m,l₁,l₂,l₃} (fun i => (a i).onDist) γ H L := by
  obtain ⟨J, hη, htr, hup⟩ := S.center_of_detected T.detected
  refine J.inducedOrbits sep hexp hdim hp twist H T.d T.roots ?_ ?_ ?_
  · filter_upwards [T.pairs] with i hi R B hR hd
    exact pair_shift W O hu hg i (hi R B hR hd)
  · filter_upwards [T.slices] with i hi R hL hR
    obtain ⟨D, hD⟩ := hi R hL hR
    exact sliced (N := N) W (hv R) D hg _ hD
  · intro j
    let U := Finset.univ.filter (fun R => L ≤ R ∧ R ≤ H)
    let J' := fun R i => (P.J R H).r (J.up R (J.translate i (J.η j)))
    let k := fun R => (J.restrictedRoots sep hexp hdim hp T.d R).induced.value (F := F)
    have he : (fun R : U => J' R.val) = fun (R : U) i => (P.J R.val H).r
        ((S.term R.val (Finset.mem_filter.mp R.property).2.1).induce
          ((S.translate i).onDist (J.η j))) := by
      funext R i
      dsimp only [J']
      rw [hup _ (Finset.mem_filter.mp R.property).2.1, htr]
    have hm : ((fun R : U => J' R.val), (P.J L H).r (J.η j)) ∈
        unitIntegralPairs.{t,m,w,l₁,l₂,l₃} (L.cut.rootCoordinates e c hr).characters
          (fun R : U => k R.val) := by
      rw [he]
      simp only [k, J.coefficient_eq sep hexp hdim hp T.d]
      exact hη j
    obtain ⟨hspan, hlim⟩ := (mem_span_unitIntegralPairs_iff (separates e c hr sep hexp hdim hp)).mp
      (Submodule.subset_span hm)
    refine ⟨hspan, hlim.trans ?_⟩
    congr 1
    funext i
    exact (Finset.sum_subtype U (fun _ => Iff.rfl) (fun R => k R i * J' R i)).symm

variable [∀ R, TopologicalSpace (P.target R).Index]

include hu hv sep twist hexp hdim hp in
/-- Apply the two point calculations at every interval of the invariant cut. -/
theorem descent_of_tests (B : O.PointMeasures) (hgen : P.generators = Set.range B.value)
    (ho : ∀ i H, B.value i ∈
      P.descent.originalPairs.{u,v,t,w,m,l₁,l₂,l₃} (fun r => (a r).onDist) H)
    (ht : ∀ i (H L : h.Interval), ⊥ < L → L ≤ H →
      ∃ (K : Type) (_ : Fintype K) (c : Basis K ℤ (lattice e σ L.roots)) (S : N.Stages a L c),
        Nonempty (S.PointTests.{u,v,w,s,t,x,y,l,f,g,m,l₁,l₂,l₃}
          O Q W.label (O.π i.val) (B.value i) H)) :
    UnitDescent.{u,v,t,w,s,m,l₁,l₂,l₃} (P.form ⊤) O (h.rootCoordinates e b hr).characters a ∧
    ∀ γ ∈ geometric A (classFilter p),
      Expansion (h.rootCoordinates e b hr).characters coordinateRadius
        (fun r => (P.form ⊤).r ((a r).onDist γ)) ((P.form ⊤).r γ) := by
  refine P.descent.descent_of_points a P.flatData B W hu
    (separates e b hr sep hexp hdim hp) hgen ho ?_
  intro i H l
  obtain ⟨K, _, c, S, ⟨T⟩⟩ := ht i H l.val l.property.1 l.property.2
  exact S.induced_of_tests W hu hv sep twist hexp hdim hp (B.localize i) T

end Langlands.Endoscopy.Weighted.InvariantCut.InductionRows
