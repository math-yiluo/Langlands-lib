import Langlands.Endoscopy.Weighted.DiagonalOrbitValues
import Langlands.Endoscopy.Weighted.DiagonalMatchedPlaces

/-! # Simultaneous orbit expansions on the diagonal product -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Ngo LocalField InvariantCoordinates MvPolynomial CentralProjection
open scoped ValuativeRel Classical
open InvariantCut InvariantFrame GMFamily

universe u v a b c w z t s
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16000
namespace RootInduction.DiagonalModel
open LocalData.LocalFactor
variable {Γ : Type v} [Group Γ] [Finite Γ]
  {D : BasedDatum.{a,b,c}} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M}
  {A : InducedDiagram E} {p : ℕ} [Fact p.Prime]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ} [CharP F p]
  {r : ℕ} [NeZero r] {B : E.DiagonalModel π r} (L : E.LocalData A π e)
  (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hg : ¬ p ∣ Nat.card Γ) (hc : E.HasChamber)
  (he : InvariantFrame σ e) (H : AuxiliaryInputs.{u,v,a,b,c,w} p)
  {Z : ToralPoint D (SeparableClosure F)} {N m : ℕ} {J : B.Jet Z N}
  {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (hx : J.Sections m x)
  (R : TameResultant B.k D.datum E.endoscopicDatum)
  {F₀ E₀ : Type u} [Field F₀] [Field E₀]
  [Algebra (B.twist.P.deckFixed true) F₀] [IsFractionRing (B.twist.P.deckFixed true) F₀]
  [Algebra (B.twist.P.rationalPatch true) E₀] [IsFractionRing (B.twist.P.rationalPatch true) E₀]
  [Algebra F₀ E₀] [IsScalarTower (B.twist.P.deckFixed true) F₀ E₀] [Algebra B.k F₀]
  (U : B.FiniteLift F₀ E₀ x)
variable {hx} (T : B.BranchList p hx) (ht : Transverse.{u,v,u} B R x)
variable (h : L.U.Normalized) (hi : ∀ i, (L.Ui i).Normalized)
    {b : RegularParameter π ρ S} (hb : B.Represents x b)

theorem lowerDiscriminant_ne_zero_of_bound
    (hbound : B.retainedOrder hx ≤ Nat.card D.I • ((N : ℝ) : WithTop ℝ)) :
    B.lowerDiscriminant true hx ≠ 0 := by
  intro hz
  rw [retainedOrder, hz, ZeroMemClass.coe_zero, map_zero, AddValuation.map_zero,
    ← WithTop.coe_nsmul] at hbound
  exact (WithTop.coe_lt_top _).not_ge hbound

namespace FiniteLift

local notation "H₀" => L.C.invariantCut.centers L.C.leviDirections hc he
local notation "T₀" => L.C.invariantCut.fixedRow L.C.leviDirections he ⊤
local notation "Ws" => T.factors L hw hg hc he H R ht
local notation "Bs" => LocalData.Auxiliary.blocks (product he (Ws)) h hi
local notation "Is" => LocalData.PeelBlocks.family (Bs) b
local notation "q₀" => Nat.card B.k
local notation "d₀" => m / 2 * B.twist.P.projectionDegree
local notation "Y₀" => U.branchProductLabels L hw hg hc he H R T ht h hi hb

/-- The original and induced orbit expansions realize the sums of the same fine table,
with the character evaluations required for each row. -/
def OrbitMatches : Prop :=
  letI := U.globalDegree_finite_kernel
  ∀ N₀ : L.C.invariantCut.Interval,
    ∃ Q ∈ faces (T₀).R ((L.C.invariantCut.fixedSpaces e).flat ⊥),
      faceSpace (T₀).R ((L.C.invariantCut.fixedSpaces e).flat ⊥) Q =
        (L.C.invariantCut.fixedSpaces e).flat N₀ ∧
      ∃ (a : ℂ) (f : Node S → ℂ),
        (∀ η, InGeneralPosition e (T₀) N₀ η →
          Nonempty (OrbitValues.{w,u,u,z,t} (Y₀) N₀ Q a q₀ η
            ((d₀) * (Nat.card D.I - N₀.roots.ncard)) (U.coarseCharacter (H₀) N₀)
            (fun z₀ => U.twistSum (H₀) N₀ z₀ q₀ (d₀) (fun s => f ((H₀).coset.node N₀ s.1.val))))) ∧
        ∀ (ha : a ≠ 0) P (hp : (U.sharedTraces (H₀) N₀ q₀ (d₀) f a ha).Eligible P),
          let I := (Is).row N₀ P hp.1
          ∀ η, InGeneralPosition (I.datum.frame e)
            (I.directions.cut.fixedRow I.directions I.invariant ⊤) ⊤ η →
            Nonempty (UnitOrbitValues.{w,u,u,z,t,s} ⊤ ∅ a q₀ η
              (nodeProducts he (Ws) b N₀ P hp.1 h hi) (Nat.card (LinearMap.ker U.globalDegree))
              (U.nodeTwistSum (H₀) N₀ q₀ (d₀) f a ha P hp))

theorem traceMatches_of_orbits
    (hbound : B.retainedOrder hx ≤ Nat.card D.I • ((N : ℝ) : WithTop ℝ)) (hm : Even m)
    (ho : U.OrbitMatches.{u,v,a,b,c,w,z,t,s} L hw hg hc he H R T ht h hi hb) :
    U.TraceMatches L hw hg hc he H R T ht h hi hb (d₀) := by
  let := U.globalDegree_finite_kernel
  have hd := lowerDiscriminant_ne_zero_of_bound hbound
  intro N₀
  obtain ⟨Q, hQ, hs, a, f, hor, hnode⟩ := ho N₀
  have ha : a ≠ 0 := by
    obtain ⟨_, η, hη, _⟩ := (ae_lift_inGeneralPosition e (T₀) N₀).exists
    obtain ⟨O⟩ := hor η hη
    let := O.group
    exact O.counts.ne_zero
  refine ⟨Q, hQ, hs, a, ha, f, ?_, ?_⟩
  · intro z₀ η hη
    obtain ⟨O⟩ := hor η hη
    exact U.productCoefficient_of_values L hw hg hc he H R T ht h hi hb N₀ Q a hd hm η O z₀
  · intro P hp z₀ I η hη
    obtain ⟨O⟩ := hnode ha P hp η hη
    exact U.nodeCoefficient_of_values L hw hg hc he H R T ht h hi hb N₀ a P hp.1 hd hm η O z₀

end FiniteLift

omit [MeasurableSpace V] [BorelSpace V] in
/-- Supply the geometric comparison by orbit expansions over the chosen function fields. -/
theorem matchedPlaces_of_orbits (hm : Even m)
    (ho : letI : MeasurableSpace V := borel V
      letI : BorelSpace V := ⟨rfl⟩
      ∀ {Z : ToralPoint D (SeparableClosure F)} {J : B.Jet Z N}
      (R : TameResultant B.k D.datum E.endoscopicDatum) {x} (hx : J.Sections m x)
      (ht : Transverse.{u,v,u} B R x), B.retainedOrder hx ≤ Nat.card D.I • ((N : ℝ) : WithTop ℝ) →
      ∀ (T : B.BranchList p hx) (b : RegularParameter π ρ S) (hb : B.Represents x b), b.Integral →
        ∀ U : B.FiniteLift (B.twist.P.functionFields true).F (B.twist.P.functionFields true).E x,
          U.OrbitMatches.{u,v,a,b,c,w,z,t,s} L hw hg hc he H R T ht h hi hb) :
    B.MatchedPlaces L hw hg hc he H h hi N m := by
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  intro Z J R x hx ht hbound T b hb hint U
  exact U.traceMatches_of_orbits L hw hg hc he H R T ht h hi hb hbound hm
    (ho R hx ht hbound T b hb hint U)

end RootInduction.DiagonalModel
end Langlands.Endoscopy.Weighted
