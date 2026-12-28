import Langlands.Endoscopy.Weighted.DiagonalTwistSum
import Langlands.Endoscopy.Weighted.DiagonalProductTwists

/-! # The original character coefficients of the diagonal branch product -/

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
local notation "Y₀" => U.branchProductLabels L hw hg hc he H R T ht h hi hb
local notation "Ws" => T.factors L hw hg hc he H R ht

variable (N₀ : L.C.invariantCut.Interval) (P : Finset (ambient e σ)) (d : ℕ) (a : ℂ)

/-- Finite coefficient of a central twist on the product of the retained and auxiliary cells. -/
def productCoefficient (z : (U.traceCenters (H₀) N₀).Twist) (η : ambient e σ) : ℂ :=
  U.coarseHitTrace (H₀) N₀ z (Nat.card B.k) d a (Y₀) he N₀ P η

theorem productCoefficient_eq (z z' : (U.traceCenters (H₀) N₀).Twist) (η : ambient e σ) :
    U.productCoefficient L hw hg hc he H R T ht h hi hb N₀ P d a z η =
      U.productCoefficient L hw hg hc he H R T ht h hi hb N₀ P d a z' η := by
  have hY := U.branchProductLabels_mem L hw hg hc he H R T ht h hi hb
  exact (U.coarseHitTrace_eq (H₀) N₀ z (Nat.card B.k) d a (Y₀) he N₀ P hY η).trans
    (U.coarseHitTrace_eq (H₀) N₀ z' (Nat.card B.k) d a (Y₀) he N₀ P hY η).symm

theorem productCoefficient_refined (z : (U.traceCenters (H₀) N₀).Twist)
    (s : U.twistFibre (H₀) N₀ z) (η : ambient e σ) :
    U.productCoefficient L hw hg hc he H R T ht h hi hb N₀ P d a z η =
      (letI := U.globalDegree_finite_kernel
       faceHitTrace (Y₀) he N₀ P a (Nat.card B.k) (d * N₀.roots.ncard) η
         (U.refinedCharacter (H₀) N₀ ((H₀).traceRefinement N₀) s.val)) := by
  rw [U.refinedCharacter_fibre (H₀) N₀ z s]
  rfl

/-- Matching the finite coefficient to fine traces in general position supplies both
original trace identities for the full product at this Levi. -/
theorem productTrace (ha : a ≠ 0) (f : ((H₀).traceRefinement N₀).Fine → ℂ)
    (hP : P ∈ faces (T₀).R ((L.C.invariantCut.fixedSpaces e).flat ⊥))
    (hs : faceSpace (T₀).R ((L.C.invariantCut.fixedSpaces e).flat ⊥) P =
      (L.C.invariantCut.fixedSpaces e).flat N₀)
    (hf : ∀ z η, InGeneralPosition e (T₀) N₀ η →
      U.productCoefficient L hw hg hc he H R T ht h hi hb N₀ P d a z η =
        U.twistSum (H₀) N₀ z (Nat.card B.k) d f)
    {Place : Type*} (J₀ : PlacePartition Place) :
    let D₀ := U.summedTraces (H₀) N₀ (Nat.card B.k) d f a ha
    D₀.OriginalCount (Nat.card B.k) d
      (((product he (Ws)).blocks h hi).original b J₀ J₀.whole N₀) ∧
    D₀.TraceDecomposition (Nat.card B.k) d := by
  refine ⟨?_, U.summedTraces_decomposition (H₀) N₀ _ _ _ _ ha⟩
  rw [LocalData.PeelBlocks.original_whole]
  exact U.summedTraces_originalCount (H₀) N₀ (Nat.card B.k) d f a ha (Y₀) he N₀ P
    (U.branchProductLabels_mem L hw hg hc he H R T ht h hi hb)
    (integralProducts he (Ws) h hi b).original (measurableProducts h hi b he (Ws)).original hP hs hf

end FiniteLift
end RootInduction.DiagonalModel
end Langlands.Endoscopy.Weighted
