import Langlands.Endoscopy.Weighted.DiagonalOrbitTrace
import Langlands.Endoscopy.Weighted.DiagonalTraceMatches

/-! # Values of diagonal orbit expansions at the required twists -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Ngo LocalField InvariantCoordinates MvPolynomial CentralProjection
open scoped ValuativeRel Classical
open InvariantCut InvariantFrame GMFamily

universe u v a b c w x y z t s j
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16000
open MeasureTheory
namespace InvariantCut
variable {Γ : Type*} [Group Γ] {D : BasedDatum} {σ : Γ →* D.datum.Aut} {M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {e : V ≃ₗ[ℝ] RealCocharacters D}
  {h : InvariantCut σ M} {T : LeviRootRow (h.fixedSpaces e) ⊤}
  {B : LeviBlock.{w,x,y} T} {A : B.Cells} {S : Type s} [AddCommGroup S] [Finite S]
  {χ : AddChar S ℂ} {d : ℝ} (Y : A.ClassLabels χ d) (he : InvariantFrame σ e) (N : h.Interval)
  (Q : Finset (ambient e σ)) (c : ℂ) (q r : ℕ) (η : ambient e σ)
  (n : ℕ) {J : Type j}

/-- An orbit expansion whose character table realizes prescribed values on a family of twists. -/
structure OrbitValues (ψ : J → AddChar S ℂ) (g : J → ℂ) where
  G : Type z
  [group : CommGroup G]
  C : CentralizerQuotient G
  table : AddChar S ℂ → ℂ
  counts : OrbitExpansion.{w,x,y,z,t,s} Y N Q c q η C n table
  realizes : ∀ i, table (ψ i) = g i

/-- For a unit-labelled row the indexing class group can be chosen with the prescribed
order. The evaluated characters must be trivial on the assigned classes. -/
structure UnitOrbitValues (A₀ : A.UnitLabels d) (order : ℕ) (g : J → ℂ) where
  K : Type s
  [group : AddCommGroup K]
  [finite : Finite K]
  card : Nat.card K = order
  inv : B.block.C → K
  ψ : J → AddChar K ℂ
  trivial : ∀ i u, ψ i (inv u) = 1
  values : OrbitValues.{w,x,y,z,t,s,j} (A₀.withInvariant inv) N Q c q η 0 ψ g

end InvariantCut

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
local notation "Y₀" => U.branchProductLabels L hw hg hc he H R T ht h hi hb
local notation "Ws" => T.factors L hw hg hc he H R ht
local notation "d₀" => m / 2 * B.twist.P.projectionDegree

variable (N₀ : L.C.invariantCut.Interval) (P : Finset (ambient e σ)) (a : ℂ)

theorem productCoefficient_of_values (ha : B.lowerDiscriminant true hx ≠ 0) (hm : Even m)
    (η : ambient e σ) {g : (U.traceCenters (H₀) N₀).Twist → ℂ}
    (O : letI := U.globalDegree_finite_kernel
         OrbitValues.{w,u,u,z,t} (Y₀) N₀ P a (Nat.card B.k) η
           ((d₀) * (Nat.card D.I - N₀.roots.ncard)) (U.coarseCharacter (H₀) N₀) g)
    (z₀ : (U.traceCenters (H₀) N₀).Twist) :
    U.productCoefficient L hw hg hc he H R T ht h hi hb N₀ P (d₀) a z₀ η = g z₀ := by
  let := U.globalDegree_finite_kernel
  let := O.group
  exact (U.productCoefficient_of_orbits L hw hg hc he H R T ht h hi hb N₀ P a
    ha hm η O.counts z₀).trans (O.realizes z₀)

variable (i : Node S) (hr : (L.C.invariantCut.cuts E).Admits N₀ i)
local notation "Bs" => LocalData.Auxiliary.blocks (product he (Ws)) h hi
local notation "Is" => LocalData.PeelBlocks.family (Bs) b
local notation "I₀" => InducedBlockFamily.row (Is) N₀ i hr
local notation "Yᵢ" => nodeProducts he (Ws) b N₀ i hr h hi

include hb in
theorem nodeCoefficient_of_values (ha : B.lowerDiscriminant true hx ≠ 0) (hm : Even m)
    (η : ambient ((I₀).datum.frame e) (I₀).datum.η) {g : U.NodeTwist → ℂ}
    (O : UnitOrbitValues.{w,u,u,z,t,s} ⊤ ∅ a (Nat.card B.k) η (Yᵢ)
      (Nat.card (LinearMap.ker U.globalDegree)) g)
    (z₀ : U.NodeTwist) :
    U.nodeCoefficient L hw hg hc he H R T ht h hi b N₀ i hr (d₀) a η = g z₀ := by
  let := O.group
  let := O.finite
  let := O.values.group
  have ht₀ := nodeCoefficient_of_orbits L hw hg hc he H R T ht h hi hb N₀ a i hr
    ha hm O.inv ∅ η O.values.counts (O.ψ z₀)
  have heq : faceHitTrace ((Yᵢ).withInvariant O.inv) (I₀).invariant ⊤ ∅ a
      (Nat.card B.k) ((d₀) * i.val.ncard) η 0 = g z₀ := by
    refine Eq.trans ?_ (ht₀.trans (O.values.realizes z₀))
    exact faceHitTrace_eq _ _ _ _ _ _ _ _ fun u => (O.trivial z₀ u).symm
  rw [unitFaceTrace_total, O.card] at heq
  exact heq

end FiniteLift
end RootInduction.DiagonalModel
end Langlands.Endoscopy.Weighted
