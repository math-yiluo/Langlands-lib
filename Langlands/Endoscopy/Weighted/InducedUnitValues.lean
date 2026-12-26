import Langlands.Endoscopy.Weighted.InducedOrbitRows
import Langlands.Endoscopy.Weighted.UnitIntegralGraph

/-! # The smaller center from the pointwise unit values -/

noncomputable section
open Filter Topology Classical Module Langlands.Endoscopy.SimultaneousTransfer
open scoped RealInnerProductSpace
namespace Langlands.Endoscopy.Weighted.InvariantCut
open Nonstandard GMFamily LogGerm OrbitalGerm Unramified Characters BasisRestriction
open Langlands.CharZeroLocalField
universe u v w s t x y l o f g m l₁ l₂ l₃

variable {Γ : Type*} [Group Γ] {D : BasedDatum.{0,x,y}} {σ : Γ →* D.datum.Aut}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (e : V ≃ₗ[ℝ] RealCocharacters D)
  {M : Set D.I} {h : InvariantCut σ M} [FiniteDimensional ℝ V]
  {I : Type} [Fintype I] (b : Basis I ℤ (lattice e σ M))
  (hr : IsRootSet (relativeRoots e σ Set.univ)) {A : Tests.{u,v}}
  (P : (h.rootCoordinates e b hr).Row A)
  {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {K : Type} [Fintype K] (L : h.Interval) (c : Basis K ℤ (lattice e σ L.roots))
  (γ : Dist A) (R : h.Interval)

/-- Distinct restrictions from the list in `R`, including zero if it occurs. -/
def restrictedList : Finset (K → ℤ) :=
  Finset.univ.image fun i : P.InLevi γ R => pullChar (matrix e L b c) (P.chars γ R i)

def restrictIndex (i : P.InLevi γ R) : restrictedList e b hr P L c γ R :=
  ⟨pullChar (matrix e L b c) (P.chars γ R i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩

/-- The signed moment on the complementary flat. The input scalar factors
are indexed directly by integral characters of the second center. -/
def smallerCoefficient (d : (K → ℤ) → ℝ) (a : Torus F K) : ℂ :=
  onFlat ((h.fixedSpaces e).relative R ⊓ ((h.fixedSpaces e).relative L)ᗮ)
    (fun j : restrictedList e b hr P L c γ R => combine e c (fun i => (j.val i : ℝ)))
    (weight Subtype.val (fun j => d j.val) a)

variable {e b hr P L c γ R} [CharZero F]

theorem CenterInduction.coefficient_eq {shift : Torus F I → Module.End ℂ (Dist A)}
    (J : CenterInduction e b hr P shift γ L c)
    (sep : LeviSeparationStatement.{w,t}) {rank dim : ℕ} (hexp : ExponentialBound F rank dim)
    (hdim : Nat.card D.I ≤ dim) (hp : 5 < residueChar F) (d : (K → ℤ) → ℝ) (R : h.Interval) :
    (J.restrictedRoots sep hexp hdim hp d R).induced.value (F := F) =
      smallerCoefficient e b hr P L c γ R d := by
  let T := J.restrictedRoots sep hexp hdim hp d R
  exact funext (signedBasis _ T.Ω' K _ T.y T.d T.ψ _ T.permitted F)

namespace InductionRows
variable {a : Torus F I → OrbitalTranslation A}
  {C : Type o} [TopologicalSpace C] [TopologicalSpace A.Index] {p : A.Index → C}
  {Y : h.Interval → Type s} [∀ R, TopologicalSpace (Y R)]
  {q : ∀ R, (P.target R).Index → Y R} {N : InductionRows e b hr P p q}
  [TopologicalSpace (P.target L).Index] (S : N.Stages a L c)

/-- A family on the interval `L ≤ R ≤ H` from one point distribution on `L`,
with its unshifted value given by the same modified orbital integral. -/
def Stages.pointValues (H : h.Interval) (k : h.Interval → Torus F K → ℂ) :
    Set (Dist (P.target L)) :=
  let T := Finset.univ.filter (fun R => L ≤ R ∧ R ≤ H)
  {η | ((fun (R : T) i => (P.J R.val H).r
        ((S.term R.val (Finset.mem_filter.mp R.property).2.1).induce ((S.translate i).onDist η))),
      (P.J L H).r η) ∈ unitIntegralPairs.{t,m,w,l₁,l₂,l₃}
        (L.cut.rootCoordinates e c hr).characters (fun R : T => k R.val)}

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] {Z : TwistedSpace G X} (W : OrbitalTranslation.Motion p a Z)
  [T2Space C] [LocallyCompactSpace C] [TotallyDisconnectedSpace C]
  [∀ R, T2Space (Y R)] [∀ R, LocallyCompactSpace (Y R)] [∀ R, TotallyDisconnectedSpace (Y R)]

/-- Construct the induced orbital data from point formulas on the three
kinds of fibers and twisted centralizer data for the restricted list. -/
theorem induced_of_points (sep : LeviSeparationStatement.{w,t})
    (twist : TwistedRootRestrictionStatement.{t,w,f,g,0})
    {rank dim : ℕ} (hexp : ExponentialBound F rank dim)
    (hdim : Nat.card D.I ≤ dim) (hp : 5 < residueChar F)
    (O : OrbitalSpace A p) (hu : ∀ g, ‖(O.ω g : ℂ)‖ = 1)
    (Q : ∀ R, OrbitalSpace (P.target R) (q R)) (hv : ∀ R g, ‖((Q R).ω g : ℂ)‖ = 1)
    {x : C} (hg : γ ∈ geometricAt A (classFilter p x)) (H : h.Interval) (d : (K → ℤ) → ℝ)
    (roots : ∀ R, L ≤ R → R ≤ H → CentralizerRootData.{t,w,f,g} F
      ((h.fixedSpaces e).relative L)ᗮ (restrictIndex e b hr P L c γ R)
      ((h.rootCoordinates e b hr).vec ∘ P.chars γ R)
      (fun j => combine e c (fun i => (j.val i : ℝ))) (P.factors γ R) (fun j => d j.val))
    (pairs : ∀ᶠ i in 𝓝[positions F (h.rootCoordinates e b hr).characters] 1,
      ∀ R B, R ≤ H → (h.fixedSpaces e).d R L B ≠ 0 →
      O.HasValues (W.label i x) {δ | (P.induce R δ, P.induce B δ) ∈
        orbitRows (h.fixedSpaces e) B H R (P.J R H) (P.J B)})
    (slices : ∀ᶠ i in 𝓝[positions F (L.cut.rootCoordinates e c hr).characters] 1,
      ∀ R, L ≤ R → R ≤ H → ∃ D : LeviSlices.{u,v,s,w} (P.J R H) (Q R),
        D.UnitData.{u,v,t,w,l,s} F ((N.term R).classes (W.label (torusMap (matrix e L b c) i) x)))
    (points : (Q L).HasValues ((N.term L).classes x)
      (S.pointValues.{u,v,w,s,t,x,y,o,m,l₁,l₂,l₃} H (fun R => smallerCoefficient e b hr P L c γ R d))) :
    P.flatData.InducedOrbits.{u,v,t,s,w,m,l₁,l₂,l₃} (fun i => (a i).onDist) γ H L := by
  obtain ⟨J, hη, htr, hup⟩ := exists_center S (Q L) (hv L) x _ points hg
  refine J.inducedOrbits sep hexp hdim hp twist H d roots ?_ ?_ ?_
  · filter_upwards [pairs] with i hi R B hR hd
    exact pair_shift W O hu hg i (hi R B hR hd)
  · filter_upwards [slices] with i hi R hL hR
    obtain ⟨D, hD⟩ := hi R hL hR
    exact sliced (N := N) W (hv R) D hg _ hD
  · intro j
    let T := Finset.univ.filter (fun R => L ≤ R ∧ R ≤ H)
    let Y := fun R i => (P.J R H).r (J.up R (J.translate i (J.η j)))
    let k := fun R => (J.restrictedRoots sep hexp hdim hp d R).induced.value (F := F)
    have he : (fun R : T => Y R.val) = fun (R : T) i => (P.J R.val H).r
        ((S.term R.val (Finset.mem_filter.mp R.property).2.1).induce
          ((S.translate i).onDist (J.η j))) := by
      funext R i
      dsimp only [Y]
      rw [hup _ (Finset.mem_filter.mp R.property).2.1, htr]
    have hm : ((fun R : T => Y R.val), (P.J L H).r (J.η j)) ∈
        unitIntegralPairs.{t,m,w,l₁,l₂,l₃} (L.cut.rootCoordinates e c hr).characters
          (fun R : T => k R.val) := by
      rw [he]
      simp only [k, J.coefficient_eq sep hexp hdim hp d]
      exact hη j
    obtain ⟨hspan, hlim⟩ := (mem_span_unitIntegralPairs_iff (separates e c hr sep hexp hdim hp)).mp
      (Submodule.subset_span hm)
    refine ⟨hspan, hlim.trans ?_⟩
    congr 1
    funext i
    exact (Finset.sum_subtype T (fun _ => Iff.rfl) (fun R => k R i * Y R i)).symm

end InductionRows
end Langlands.Endoscopy.Weighted.InvariantCut
