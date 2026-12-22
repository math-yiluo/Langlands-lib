import Langlands.Stabilization.Geometric.ParabolicForms
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index

/-! # The contribution of one orbit to Arthur's parabolic forms -/

noncomputable section
set_option autoImplicit false
open Langlands.Global MulAction
open scoped Classical

universe u v w r s

namespace Langlands.Stabilization.Geometric.ParabolicTerms

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {TV : GeometricTests ζ V} (P : ParabolicTerms.{u,v,w,r} TV)

/-- Common-coefficient summand after comparison on the proper Levi. -/
def differenceTerm (L : P.Levi) (f : TV.space) (γ : (P.term L).basis.Γ) : ℂ :=
  (P.term L).coefficients.a γ * ((P.term L).endoscopicWeighted γ f - (P.term L).weighted γ f)

/-- Inner sum for a single Levi, with all its auxiliary data and weights. -/
def stableBlock (L : P.Levi) (f : TV.space) : ℂ :=
  ∑ e, (((P.term L).endo e).iota : ℂ) * ∑ᶠ δ, P.stableTerm L e f δ

variable (f : TV.space) (hf : P.FiniteAt f)
  (ha : ∀ L γ, (P.term L).coefficients.aEnd γ = (P.term L).coefficients.a γ)

include ha in
theorem differenceTerm_eq (L : P.Levi) :
    P.differenceTerm L f = P.endoscopicTerm L f - P.invariantTerm L f := by
  funext γ
  rw [Pi.sub_apply, differenceTerm, endoscopicTerm, invariantTerm, ha, mul_sub]

include hf ha in
theorem finite_differenceTerm (L : P.Levi) :
    (Function.support (P.differenceTerm L f)).Finite := by
  rw [P.differenceTerm_eq f ha]
  exact ((hf L).2.1.union (hf L).1).subset (Function.support_sub _ _)

include hf ha in
theorem sub_par_eq_sum : P.endoscopicPar f - P.invariantPar f =
    ∑ L, P.weylRatio L * ∑ᶠ γ, P.differenceTerm L f γ := by
  rw [endoscopicPar, invariantPar, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro L _
  rw [← mul_sub, P.differenceTerm_eq f ha, ← finsum_sub_distrib (hf L).2.1 (hf L).1]
  rfl

variable {W : Type s} [Group W] [Fintype W] [MulAction W P.Levi] (M : P.Levi)

/-- Weyl orders for the orbit of `M`. The subgroup is the Weyl group of
`M` inside the Weyl group of the ambient minimal Levi. -/
structure OrbitOrders (W : Type s) [Group W] [Fintype W] [MulAction W P.Levi] where
  internal : Subgroup W
  fixes : internal ≤ stabilizer W M
  ambient : P.weylCard = Nat.card W
  conjugates : ∀ L ∈ orbit W M, (P.term L).weylCard = Nat.card internal

variable (R : P.OrbitOrders M W)

/-- Index of the internal Weyl group in the stabilizer of the Levi. -/
def OrbitOrders.relativeOrder : ℕ := R.internal.relIndex (stabilizer W M)

include R in
theorem orbit_weight (J : P.Levi → ℂ)
    (horb : ∀ L ∈ orbit W M, J L = J M) (hoff : ∀ L ∉ orbit W M, J L = 0) :
    ∑ L, P.weylRatio L * J L = (R.relativeOrder : ℂ)⁻¹ * J M := by
  let S := (orbit W M).toFinset
  have hS : ∀ L, L ∈ S ↔ L ∈ orbit W M := fun _ => Set.mem_toFinset
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun L _ h => by
    rw [hoff L (mt (hS L).mpr h), mul_zero])]
  have e : ∀ L ∈ S, P.weylRatio L * J L = (Nat.card R.internal : ℂ) / Nat.card W * J M := by
    intro L h
    rw [weylRatio, R.ambient, R.conjugates L ((hS L).mp h), horb L ((hS L).mp h)]
  rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul]
  have hc : S.card * R.relativeOrder * Nat.card R.internal = Nat.card W := by
    have hi := Subgroup.relIndex_mul_card R.internal (stabilizer W M)
    rw [inf_of_le_left R.fixes] at hi
    rw [Nat.mul_assoc, OrbitOrders.relativeOrder, hi]
    unfold S
    rw [Set.toFinset_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact card_orbit_mul_card_stabilizer_eq_card_group W M
  have he : (S.card : ℂ) * R.relativeOrder * Nat.card R.internal = (Nat.card W : ℂ) := by
    exact_mod_cast hc
  have hn : (Nat.card W : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hr : (R.relativeOrder : ℂ) ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_mul] at he
    exact hn he.symm
  field_simp
  ring_nf at he ⊢
  linear_combination J M * he

include R hf ha in
theorem sub_par_orbit
    (horb : ∀ L ∈ orbit W M, (∑ᶠ γ, P.differenceTerm L f γ) = ∑ᶠ γ, P.differenceTerm M f γ)
    (hoff : ∀ L ∉ orbit W M, (∑ᶠ γ, P.differenceTerm L f γ) = 0) :
    P.endoscopicPar f - P.invariantPar f =
      (R.relativeOrder : ℂ)⁻¹ * ∑ᶠ γ, P.differenceTerm M f γ := by
  rw [P.sub_par_eq_sum f hf ha]
  exact P.orbit_weight M R (fun L => ∑ᶠ γ, P.differenceTerm L f γ) horb hoff

include R in
theorem stablePar_orbit
    (horb : ∀ L ∈ orbit W M, P.stableBlock L f = P.stableBlock M f)
    (hoff : ∀ L ∉ orbit W M, P.stableBlock L f = 0) :
    P.stablePar f = (R.relativeOrder : ℂ)⁻¹ * P.stableBlock M f :=
  P.orbit_weight M R (fun L => P.stableBlock L f) horb hoff

end Langlands.Stabilization.Geometric.ParabolicTerms
