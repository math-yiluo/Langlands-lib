import Langlands.Endoscopy.Weighted.SimpleEvaluation
import Langlands.Endoscopy.Weighted.DiagonalGenericPoint

/-! # Auxiliary evaluations on a diagonal pencil -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
open Nonstandard Ngo InvariantCoordinates MvPolynomial LocalField
open scoped ValuativeRel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 16000

universe u t v'
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ]
  {π : UnramifiedQuotient F Γ} {D : BasedDatum} {ρ σ : Γ →* D.datum.Aut}
  {S M : Set D.I} {E : RootInduction ρ σ S M} {n : ℕ} [NeZero n] (B : E.DiagonalModel π n)
  {K : Type t} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {Δ : Type v'} [Group Δ] [Finite Δ]
  (δ : UnramifiedQuotient K Δ) [Algebra B.k (SeparableClosure K)]

local notation "I" => Fin (Module.finrank ℤ D.X)
local notation "ν" => algebraicExtensionAddValuation K (SeparableClosure K)

/-- An integral embedding of one chart at a place, with the action of the
local quotient on the deck coordinates and the residue degree. -/
structure Branch where
  side : Bool
  deck : Δ →* rootsOfUnity n B.K
  chart : B.twist.P.rationalPatch side →ₐ[B.k] SeparableClosure K
  injective : Function.Injective chart
  integral (a) : 0 ≤ ν (chart a)
  equivariant (τ : Gal(SeparableClosure K/K)) (a) :
    τ (chart a) = chart (B.twist.P.rationalDeck side (deck (δ.proj τ)) a)
  degree : ℕ
  cardinality : residueCardinality K = Nat.card B.k ^ degree

/-- The split marked branch has degree one and trivial deck action. -/
def splitBranch : B.Branch π where
  side := false
  deck := 1
  chart := B.twist.localChart false
  injective := B.twist.localChart_injective false
  integral _ := B.twist.E.integral _
  equivariant τ a := by rw [B.twist.localDeck_spec, B.twist.localDeck_split]; rfl
  degree := 1
  cardinality := by rw [pow_one, B.card]

namespace Branch
variable {B δ} (P : B.Branch δ)

theorem positive : 0 < P.degree := by
  apply Nat.pos_of_ne_zero
  intro h
  have he := P.cardinality
  rw [h, pow_zero] at he
  exact (residueCardinality_gt_one K).ne he.symm

/-- Expansion of the basic invariants in the chosen chart. -/
def values (x : I → B.twist.P.Pair) (i : I) : SeparableClosure K :=
  P.chart (B.twist.P.sectionComponent P.side (x i))

theorem polynomial (x : I → B.twist.P.Pair) (g : MvPolynomial I B.k) :
    aeval (P.values x) g = P.chart (aeval (fun i => B.twist.P.sectionComponent P.side (x i)) g) :=
  (comp_aeval_apply _ P.chart g).symm

variable [Algebra B.k K] [IsScalarTower B.k K (SeparableClosure K)]
  {Z : ToralPoint D (SeparableClosure F)} {N m : ℕ} {J : B.Jet Z N}
  {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair}

theorem rational (hx : J.Sections m x) :
    RationalQuotient δ (E.endoscopicAction.comp (B.twist.d.comp P.deck)) (point B.data.T (P.values x)) := by
  have hl : LinearAction B.data.T (E.endoscopicAction.comp (B.twist.d.comp P.deck)) :=
    fun g => B.data.linear (P.deck g)
  apply (hl.rational_iff_matrix δ _).mpr
  intro τ i
  rw [values, P.equivariant, ← B.twist.P.sectionComponent_deck, hx.compatible]
  let j := P.chart.toLinearMap.comp (B.twist.P.sectionComponent P.side)
  exact (map_sum j _ _).trans (Finset.sum_congr rfl fun _ _ => map_smul j _ _)

/-- Rationality and integrality follow from the section action and the chart. -/
def evaluation (hx : J.Sections m x) (R : TameResultant B.k D.datum E.endoscopicDatum)
    (hs : ν (aeval (P.values x) (E.reducedDiscriminant B.data.T R)) ≤ 1) :
    E.SimpleEvaluation δ (B.twist.d.comp P.deck) B.data.T R where
  v := P.values x
  integral _ := P.integral _
  rational := P.rational hx
  simple := hs

end Branch

variable {B} {Z : ToralPoint D (SeparableClosure F)} {N m : ℕ} {J : B.Jet Z N}
  {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair}

private theorem unit_order {a : PowerSeries B.K} (ha : PowerSeries.constantCoeff a ≠ 0) :
    algebraicExtensionAddValuation F (SeparableClosure F) (B.twist.E.embed a) = 0 := by
  obtain ⟨b, hb⟩ := (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr ha)).exists_right_inv
  have h := congrArg (fun z => algebraicExtensionAddValuation F (SeparableClosure F)
    (B.twist.E.embed z)) hb
  rw [map_mul, AddValuation.map_mul, map_one, AddValuation.map_one] at h
  exact le_antisymm ((le_add_of_nonneg_right (B.twist.E.integral b)).trans h.le)
    (B.twist.E.integral a)

/-- At the prescribed split branch the reduced discriminant is a unit. -/
theorem split_order (hx : J.Sections m x) (R : TameResultant B.k D.datum E.endoscopicDatum) :
    algebraicExtensionAddValuation F (SeparableClosure F)
      (aeval (B.splitBranch.values x) (E.reducedDiscriminant B.data.T R)) = 0 := by
  rw [Branch.polynomial]
  let o := B.twist.P.markedPoint false
  let y := fun i => (x i).2
  let g := E.reducedDiscriminant B.data.T R
  change algebraicExtensionAddValuation F (SeparableClosure F)
    (B.twist.E.embed (o.series (aeval y g))) = 0
  apply unit_order (B := B)
  rw [o.constantCoeff_series]
  change o.residue (aeval y g) ≠ 0
  have he : (fun i => o.residue (y i)) = B.data.splitValues := funext hx.split
  rw [comp_aeval_apply, he]
  exact (E.aeval_reducedDiscriminant_ne_zero_iff B.data.T R _).mpr B.data.split_ne_zero

end Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
