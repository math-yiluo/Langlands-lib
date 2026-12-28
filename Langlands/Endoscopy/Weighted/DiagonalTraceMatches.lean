import Langlands.Endoscopy.Weighted.DiagonalNodeTrace
import Langlands.Endoscopy.Weighted.DiagonalTraceComparison

/-! # Shared trace comparisons on the diagonal product -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Ngo LocalField InvariantCoordinates MvPolynomial CentralProjection
open scoped ValuativeRel Classical
open InvariantCut InvariantFrame GMFamily

universe u v a b c w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16000
namespace RootInduction.DiagonalModel
open LocalData.LocalFactor
namespace FiniteLift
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

local notation "H₀" => L.C.invariantCut.centers L.C.leviDirections hc he
local notation "T₀" => L.C.invariantCut.fixedRow L.C.leviDirections he ⊤
local notation "Ws" => T.factors L hw hg hc he H R ht
local notation "Bs" => LocalData.Auxiliary.blocks (product he (Ws)) h hi
local notation "Is" => LocalData.PeelBlocks.family (Bs) b
local notation "q₀" => Nat.card B.k
variable (d : ℕ)

/-- At each ambient Levi, compare the finite coefficients on the original face and
the induced rows with the character sums of one table on the coroot tower. -/
def TraceMatches : Prop :=
  ∀ N₀ : L.C.invariantCut.Interval,
    ∃ Q ∈ faces (T₀).R ((L.C.invariantCut.fixedSpaces e).flat ⊥),
      faceSpace (T₀).R ((L.C.invariantCut.fixedSpaces e).flat ⊥) Q =
        (L.C.invariantCut.fixedSpaces e).flat N₀ ∧
      ∃ (a : ℂ) (ha : a ≠ 0) (f : Node S → ℂ),
        (∀ z η, InGeneralPosition e (T₀) N₀ η →
          U.productCoefficient L hw hg hc he H R T ht h hi hb N₀ Q d a z η =
            U.twistSum (H₀) N₀ z q₀ d (fun s => f ((H₀).coset.node N₀ s.1.val))) ∧
        ∀ P (hp : (U.sharedTraces (H₀) N₀ q₀ d f a ha).Eligible P) (z : U.NodeTwist),
          let I := (Is).row N₀ P hp.1
          ∀ η, InGeneralPosition (I.datum.frame e)
            (I.directions.cut.fixedRow I.directions I.invariant ⊤) ⊤ η →
            U.nodeCoefficient L hw hg hc he H R T ht h hi b N₀ P hp.1 d a η =
              U.nodeTwistSum (H₀) N₀ q₀ d f a ha P hp z

/-- The two coefficient comparisons imply the four trace identities for any
partition into retained and auxiliary places. -/
theorem traceCounts_of_matches
    (hf : U.TraceMatches L hw hg hc he H R T ht h hi hb d)
    {Place : Type*} (J₀ : PlacePartition Place) :
    (Bs).TraceCounts b J₀ q₀ d := by
  intro N₀
  obtain ⟨Q, hQ, hs, a, ha, f, ho, hn⟩ := hf N₀
  have hor := U.productTrace L hw hg hc he H R T ht h hi hb N₀ Q d a ha
    (fun s => f ((H₀).coset.node N₀ s.1.val)) hQ hs ho J₀
  exact ⟨U.sharedTraces (H₀) N₀ q₀ d f a ha, U.nodeSums (H₀) N₀ q₀ d f a ha,
    hor.1, hor.2, U.nodeTrace L hw hg hc he H R T ht h hi b N₀ d a ha f hn J₀⟩

end FiniteLift
end RootInduction.DiagonalModel
end Langlands.Endoscopy.Weighted
