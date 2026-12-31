import Langlands.Endoscopy.Weighted.LeviArcs

/-! # Descent on an orbital basis under the dimension bound -/

noncomputable section
open Filter Topology Classical Module Langlands.Endoscopy.SimultaneousTransfer
open scoped RealInnerProductSpace
namespace Langlands.Endoscopy.Weighted
open GMFamily LogGerm OrbitalGerm Unramified BasisRestriction LeviRootRow
open Langlands.CharZeroLocalField
universe u v w s t x y l f g m l₁ l₂ l₃ z r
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
variable [CharZero F] [T2Space C] [LocallyCompactSpace C] [TotallyDisconnectedSpace C]
  [∀ R, T2Space (Y R)] [∀ R, LocallyCompactSpace (Y R)] [∀ R, TotallyDisconnectedSpace (Y R)]
  (W : OrbitalTranslation.Motion p a Z)

/-- Induced orbit identities for a single intermediate Levi. Separation
is required only on the smaller center, in its given basis. -/
theorem Stages.induced_of_separation (hu : ∀ g, ‖(O.ω g : ℂ)‖ = 1)
    (hv : ∀ R g, ‖((Q R).ω g : ℂ)‖ = 1)
    (twist : TwistedRootRestrictionStatement.{t,w,f,g,0})
    (hs : SeparatesConstants F (L.cut.rootCoordinates e c hr).characters)
    {B : O.PointMeasures} {j : O.Relevant} {H : h.Interval}
    (T : S.IntervalTests.{u,v,w,s,t,x,y,l,f,g,m,l₁,l₂,l₃} O Q W.label B j H) :
    P.flatData.InducedOrbits.{u,v,t,s,w,m,l₁,l₂,l₃} (fun i => (a i).onDist) (B.value j) H L := by
  let γ := B.value j
  have hg := B.localize j
  have hd : (N.term L).Detected T.measures (O.π j.val) γ
      (S.intervalPoints.{u,v,w,s,t,x,y,m,l₁,l₂,l₃} γ H T.d) :=
    ((N.term L).detected_value_iff T.measures _ B j).mpr T.test
  obtain ⟨J, hη, htr, hup⟩ := S.center_of_detected hd
  let D' := J.arcImages hs T.d
  refine ⟨?_, J.arcFamily hs, fun R => (D' R).induced, ?_, ?_, ?_, ?_⟩
  · filter_upwards [T.pairs] with i hi R B' hR hD
    exact pair_shift W O hu hg i (hi R B' hR hD)
  · intro R hl hR
    let C' := h.rootCoordinates e b hr
    refine ⟨⟨P.InLevi γ R, (D' R).Ω', C'.vec ∘ P.chars γ R, (D' R).y,
      (D' R).q, P.factors γ R, (D' R).d, P.chars γ R, (D' R).ψ,
      C'.hasFlats L R (P.chars γ R) (fun i => Finset.mem_filter.mpr ⟨P.mem γ i.val, i.prop⟩),
      (D' R).project, (D' R).restrict, ?_, ?_, ⟨(D' R).permitted, fun _ => rfl⟩⟩⟩
    · intro i
      refine (factors_of_upper e b hr P L c γ twist T.roots hl hR i).trans ?_
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext k
      simp only [Finset.mem_filter]
      rfl
    · exact fun B' hD => ⟨C'.permitted B' (P.chars γ R) (fun i => P.mem γ i.val),
        fun a => P.original (((h.fixedSpaces e).d_ne_zero_iff R L B').mp hD).2.1 a⟩
  · exact fun R _ _ B' hD _ => partner_characters e b hr P (J.arcFamily hs) c rfl rfl R B' hD
  · filter_upwards [T.slices] with i hi R hL hR
    obtain ⟨D, hD⟩ := hi R hL hR
    exact sliced (N := N) W (hv R) D hg _ hD
  · intro i
    have hm : J.η i ∈ S.movingPoints.{u,v,w,s,t,x,y,m,l₁,l₂,l₃} γ (upperRow e hr H) T.d := by
      have hn := hη i
      simp only [Stages.intervalPoints, Set.mem_ofPred_eq] at hn
      exact hn.moving (h.fixedSpaces_sup e) hs
    let U := Finset.univ.filter (fun R => L ≤ R ∧ R ≤ H)
    let f := fun R b => (P.J R H).r (J.up R (J.translate b (J.η i)))
    let k := fun R => (D' R).induced.value (F := F)
    have hpair : ((fun R : U => f R.val), (P.J L H).r (J.η i)) ∈
        unitIntegralPairs.{t,m,w,l₁,l₂,l₃} (L.cut.rootCoordinates e c hr).characters
          (fun R : U => k R.val) := by
      have he : (fun R : U => f R.val) = fun (R : U) b => (P.J R.val H).r
          ((S.term R.val (Finset.mem_filter.mp R.property).2.1).induce
            ((S.translate b).onDist (J.η i))) := by
        funext R b
        dsimp only [f]
        rw [hup _ (Finset.mem_filter.mp R.property).2.1, htr]
      rw [he]
      simp only [k, D', J.arc_coefficient_eq hs T.d]
      exact S.movingPoints_subset hm
    obtain ⟨hspan, hlim⟩ := (mem_span_unitIntegralPairs_iff hs).mp (Submodule.subset_span hpair)
    refine ⟨hspan, hlim.trans ?_⟩
    congr 1
    funext b
    exact (Finset.sum_subtype U (fun _ => Iff.rfl) (fun R => k R b * f R b)).symm

namespace BasisIntervals
open OrbitalTranslation
variable [∀ R, TopologicalSpace (P.target R).Index] {label : Torus F I → C → C}
  {a' : Torus F I → OrbitalTranslation A}

/-- Use a different permutation of orbital indices realizing the same action
on tests. In particular the measures defining the basis can be kept fixed. -/
def changeTranslation (T : BasisIntervals.{u,v,w,s,t,x,y,l,f,g,m,l₁,l₂,l₃,r} N O Q a label)
    (ht : ∀ i, (a i).test = (a' i).test) :
    BasisIntervals.{u,v,w,s,t,x,y,l,f,g,m,l₁,l₂,l₃,r} N O Q a' label where
  unit := T.unit
  units := T.units
  B := T.B
  generators := T.generators
  original j H := by
    have hd (i : Torus F I) : (a i).onDist = (a' i).onDist := by
      apply congrArg LinearMap.dualMap
      apply LinearMap.ext
      intro b
      obtain ⟨b, rfl⟩ := A.kernel.mkQ_surjective b
      exact congrArg A.classOf (DFunLike.congr_fun (ht i) b)
    simpa only [hd] using T.original j H
  induced j H L hL hH := by
    obtain ⟨K, _, c, S, ⟨hS⟩⟩ := T.induced j H L hL hH
    exact ⟨K, inferInstance, c, S.changeTranslation ht, hS.changeTranslation ht⟩

/-- Simultaneous unit descent and geometric expansion. The bound for the
absolute roots works uniformly at every intermediate Levi. -/
theorem descent_of_bound
    (T : BasisIntervals.{u,v,w,s,t,x,y,l,f,g,m,l₁,l₂,l₃,r} N O Q a W.label)
    (twist : TwistedRootRestrictionStatement.{t,w,f,g,0})
    {rank dim : ℕ} (hexp : ExponentialBound F rank dim) (hdim : Nat.card D.I ≤ dim) :
    UnitDescent.{u,v,t,w,s,m,l₁,l₂,l₃} (P.form ⊤) O (h.rootCoordinates e b hr).characters a ∧
    ∀ γ ∈ geometric A (classFilter p),
      Expansion (h.rootCoordinates e b hr).characters coordinateRadius
        (fun r => (P.form ⊤).r ((a r).onDist γ)) ((P.form ⊤).r γ) := by
  have hs := separates_of_bound (h := h) e b hr hexp hdim
  refine P.descent.descent_of_basis a P.flatData T.B W T.unit hs T.generators ?_ ?_
  · intro j H
    exact P.original_of_moving (T := upperRow e hr H)
      ((T.original j H).moving (h.fixedSpaces_sup e) hs)
  · intro j H l
    obtain ⟨K, _, c, S, ⟨U⟩⟩ := T.induced j H l.val l.property.1 l.property.2
    exact S.induced_of_separation W T.unit T.units twist (separates_of_bound e c hr hexp hdim) U

/-- The motion on the chart may permute the orbital indices differently.
Only the pullback of tests and the motion of classes need to agree. -/
theorem chartDescent_of_bound
    (T : BasisIntervals.{u,v,w,s,t,x,y,l,f,g,m,l₁,l₂,l₃,r} N O Q a label)
    (twist : TwistedRootRestrictionStatement.{t,w,f,g,0})
    {rank dim : ℕ} (hexp : ExponentialBound F rank dim) (hdim : Nat.card D.I ≤ dim)
    {G X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
    {Z : TwistedSpace G X} {z : Torus F I →* G} {d : Chart A X} {R : Ordinary A}
    (ambient : P.form ⊤ = R) (U : Motion p a' Z)
    (hz : U.z = z) (hl : U.label = label) (hc : U.chart = d)
    (ht : ∀ i, (a i).test = (a' i).test) :
    ChartDescent.{u,v,t,w,s,m,l₁,l₂,l₃} R O (h.rootCoordinates e b hr).characters d Z z := by
  subst label
  refine ⟨a', fun i f => ?_, ?_⟩
  · rw [← hc, U.pull, hz]
  · rw [← ambient]
    exact ((T.changeTranslation ht).descent_of_bound U twist hexp hdim).1

end BasisIntervals
end InvariantCut.InductionRows
end Langlands.Endoscopy.Weighted
