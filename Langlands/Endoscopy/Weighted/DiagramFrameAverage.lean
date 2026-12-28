import Langlands.Endoscopy.Weighted.DiagramFrameRow
import Langlands.Endoscopy.Weighted.IntegralTwistFamily

/-! # Integral twists and the average over a compact matching family -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted.DiagramFrame.Logarithm.Parameter.Family
open GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open Langlands.Endoscopy.Weighted.Unramified
open DiagramMatchingParameterProof DiagramMatchingRow MatchingFibresCount
open scoped GeometricLie

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
attribute [local instance] diagramTopology affineG

universe a b d e m v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {Q : DiagramFrame D}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {δ : X}
  {P : InducedRegular.{a,b,d,0,e,0} F} {H : Type m} [Group H] [TopologicalSpace H]
  {R : CompactOrigin P.R H} {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O}
  (M : DiagramLeviModel C) (j : P.L.rows.regular)
  {I : DiagramJordan D (C.target (P.L.q j.val))} {L : Q.Logarithm I}
  {A : L.Parameter O δ} (V : A.Family)

local notation "Ω" => SeparableClosure F
local notation "Γ" => Ω ≃ₐ[F] Ω
local notation "ι₀" => twistRationalMap F D.G
local notation "T₀" => A.residual.twist

variable {j}

abbrev Good := {i // V.survives i}

abbrev Retained := {q : V.Pairs // V.survives q.val.1}

abbrev Above (i : V.Good) := {q : V.Pairs // q.val.1 = i.val}

/-- Reindex the surviving pairs by their numbered twists. -/
def numbered (z : Fin (Nat.card V.Good) ≃ V.Good) : (Σ i, V.Above (z i)) ≃ V.Retained :=
  Equiv.ofBijective (fun p => ⟨p.2.val, by rw [p.2.property]; exact (z p.1).property⟩) (by
    constructor
    · rintro ⟨i, p⟩ ⟨k, q⟩ he
      have h : p.val = q.val := congrArg Subtype.val he
      have hik : i = k := z.injective (Subtype.ext (p.property.symm.trans
        ((congrArg (fun r : V.Pairs => r.val.1) h).trans q.property)))
      subst k
      exact congrArg (Sigma.mk i) (Subtype.ext h)
    · intro p
      obtain ⟨i, hi⟩ := z.surjective ⟨p.val.val.1, p.property⟩
      exact ⟨⟨i, ⟨p.val, congrArg Subtype.val hi.symm⟩⟩, rfl⟩)

namespace Row
variable {M V} (U : V.Row M j)

/-- All the group and Lie representatives on the surviving twists, with
the same class labels as before restriction. -/
theorem integral_rows (hn : Nonempty V.Good) (z : Fin (Nat.card V.Good) ≃ V.Good) :
    (∀ i, Finite (V.Above (z i))) ∧
    ∃ (D₁ : SurvivingClasses P j (fun i => V.Above (z i)))
      (W : IntegralTwistFamily R U.levi A.E L.Z₀ D₁),
      (∀ i, W.y i = V.t (z i).val) ∧ (∀ i q, W.x i q = q.val.val.2) ∧
      ∀ p, D₁.label p = U.label p.2.val := by
  obtain ⟨D₁, hg, hp, hf, -⟩ := (U.retained hn).2 z
  let t := fun i => V.t (z i).val
  let f := fun i (q : V.Above (z i)) => q.val.val.2
  have hr (i) : Set.range (f i) = V.S (z i).val := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      have h := q.val.property
      rw [q.property] at h
      exact h
    · intro hx
      exact ⟨⟨⟨⟨_, x⟩, hx⟩, rfl⟩, rfl⟩
  have hs : RepresentsTwistedLieClasses Γ ι₀ (T₀).N L.Z₀ t (fun i => Set.range (f i)) := by
    simp_rw [hr]
    exact ⟨fun i => V.lie.1 _, fun i => V.lie.2.1 _, fun i => V.lie.2.2 _⟩
  have hinj (i) : Function.Injective (f i) := fun p q h =>
    Subtype.ext (Subtype.ext (Prod.ext (p.property.trans q.property.symm) h))
  have he (i) (q : V.Above (z i)) : D₁.ϕ ⟨i, q⟩ =
      U.levi.point (descentPoint B A.E.exp (T₀).base (t i) (f i q)) := by
    rw [hp]
    change U.levi.point (descentPoint B A.E.exp (T₀).base (V.t q.val.val.1) q.val.val.2) = _
    rw [q.property]
  refine ⟨hf, D₁, IntegralTwistFamily.of_reps U.chart A.domain A.neutral t f
    (fun i => V.reps.mem _) (fun i => V.integral _ (z i).property) hs hinj hg he,
    fun _ => rfl, fun _ _ => rfl, fun p => ?_⟩
  apply D₁.label_eq
  rw [hp]
  exact U.label_spec _

def summand (p : V.Pairs) : ℂ := (P.sums j).factor (U.label p) * (P.sums j).integral (U.label p)

theorem summand_zero (p : V.Pairs) (h : ¬ V.survives p.val.1) : U.summand p = 0 := by
  have hm : ∀ a, P.R.space.conj a ((P.sums j).δ (U.label p)) ∉ P.R.coset := by
    obtain ⟨g, -, hg⟩ := U.label_spec p
    intro a ha
    apply h
    apply U.support p (g⁻¹ * a)
    rw [← hg, ← P.R.space.conj_mul, mul_inv_cancel_left]
    exact ha
  have hz : (P.sums j).integral (U.label p) = 0 := by
    rw [← (P.comparison unitSpan movingOrder).integral j (U.label p)]
    exact LinearMap.mem_ker.mp (offUnitSpan_le_ker.{a,b,0,e,0} F P.R P.top
      (Submodule.subset_span ⟨_, _, _, P.integrals j (U.label p), hm⟩))
  rw [summand, hz, mul_zero]

/-- Formula (2) with the empty case proved by exclusion. -/
theorem average_retained [Fintype V.Retained] :
    (P.sums j).transferred = (Nat.card V.Good : ℂ)⁻¹ * ∑ p : V.Retained, U.summand p.val := by
  classical
  by_cases hn : Nonempty V.Good
  · obtain ⟨z⟩ := (U.retained hn).1
    obtain ⟨hf, D₁, _, -, -, hlabel⟩ := U.integral_rows hn z
    let _ := fun i => Fintype.ofFinite (V.Above (z i))
    refine D₁.transferred_eq_average.trans ?_
    congr 1
    let g := fun p : Σ i, V.Above (z i) => (P.sums j).factor (D₁.label p) *
      (P.sums j).integral (D₁.label p)
    refine (Fintype.sum_sigma g).symm.trans ?_
    refine Fintype.sum_equiv (V.numbered z) _ _ fun p => ?_
    unfold g summand
    rw [hlabel]
    rfl
  · have h := not_nonempty_iff.mp hn
    have hz (k : P.Rep j) : (P.sums j).integral k = 0 := by
      rw [← (P.comparison unitSpan movingOrder).integral j k]
      exact LinearMap.mem_ker.mp (offUnitSpan_le_ker.{a,b,0,e,0} F P.R P.top
        (Submodule.subset_span ⟨_, _, _, P.integrals j k, U.exclude h _ ((P.sums j).reps.mem k)⟩))
    let _ : Fintype V.Good := Fintype.ofIsEmpty
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero, Nat.cast_zero, inv_zero, zero_mul]
    exact Finset.sum_eq_zero fun k _ => by rw [hz, mul_zero, zero_div]

theorem average [Fintype V.Pairs] :
    (P.sums j).transferred = (Nat.card V.Good : ℂ)⁻¹ * ∑ p : V.Pairs, U.summand p := by
  classical
  let good : V.Pairs → Prop := fun q => V.survives q.val.1
  rw [U.average_retained, ← Finset.sum_subtype (Finset.univ.filter good) (by simp [good]) U.summand,
    Finset.sum_filter_of_ne fun q _ => not_imp_comm.mp (U.summand_zero q)]

end Row
end Langlands.Endoscopy.Weighted.DiagramFrame.Logarithm.Parameter.Family
