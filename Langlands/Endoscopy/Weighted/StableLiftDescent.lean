import Langlands.Endoscopy.Weighted.DescentReindex
import Langlands.Endoscopy.Weighted.StableTower

/-! # Stable descent through the identity lift -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

universe u v z k

/-- Lie values before summation over the elliptic lifts in the expression J.
The Levi indices, centers and determinants vary with the lift. -/
structure EpsilonValues {T : Type z} [CommGroup T] (D : EndoscopicLifts T) where
  levi : D.toLiftCoset.Lift → Type k
  [finite : ∀ q, Fintype (levi q)]
  d : ∀ q, levi q → ℝ
  center : ∀ q, levi q → Subgroup T
  stable : ∀ q : D.inducedElliptic, levi q.val → ℂ

attribute [instance] EpsilonValues.finite

namespace EpsilonValues
variable {T : Type z} [CommGroup T] {D : EndoscopicLifts T} (V : EpsilonValues D)

/-- The inner sum in J, including the fixed-center denominator in `e`. -/
def value (q : D.inducedElliptic) : ℂ :=
  ∑ L, (stableDescentCoeff (V.d q.val L) (D.induced q.val) D.M'
    (V.center q.val L) : ℂ) * V.stable q L

theorem sum_eq [Fintype D.inducedElliptic] :
    epsilonDescentSum D V.levi V.d V.center V.stable = endoscopicRegularSum D V.value := rfl

end EpsilonValues

/-- Lifts of the trivial Levi datum at one node of the recursion.
`none` is the original group and `some s` is the proper lift indexed by `s`. -/
structure TrivialLiftRow {α : Type u} (H : StableTower.{u,v} α) (i : α)
    {T : Type z} [CommGroup T] (D : EndoscopicLifts T) where
  trivial : D.s = 1
  levi : D.M' = D.fixedM
  ambient : D.induced D.toLiftCoset.base = D.fixedG
  lifts : Option (H.proper i) ≃ D.inducedElliptic
  base : lifts none = D.trivialLift ambient
  index : ∀ s, D.ambientIndex (lifts (some s)) = H.index i s

namespace TrivialLiftRow
variable {α : Type u} {H : StableTower.{u,v} α} {i : α} {T : Type z} [CommGroup T]
  {D : EndoscopicLifts T} (A : TrivialLiftRow H i D)

include A in
theorem leviIndex_eq_one : D.leviIndex = 1 := by
  rw [EndoscopicLifts.leviIndex, A.levi, centerIndex, Subgroup.relIndex_eq_one.mpr D.fixedM_le]

theorem coefficient_none : D.coefficient (A.lifts none) = 1 := by
  rw [EndoscopicLifts.coefficient, A.leviIndex_eq_one, A.base]
  change (↑(1 : ℕ) : ℚ) / ↑(centerIndex D.G (D.induced D.toLiftCoset.base)) = 1
  rw [A.ambient, centerIndex, Subgroup.relIndex_eq_one.mpr D.fixedG_le]
  norm_num

theorem coefficient_some (s : H.proper i) :
    (D.coefficient (A.lifts (some s)) : ℂ) = (H.index i s : ℂ)⁻¹ := by
  rw [EndoscopicLifts.coefficient, A.leviIndex_eq_one, A.index]
  simp [one_div]

/-- Separate the base summand with its coefficient computed from the centers. -/
theorem expand [Fintype D.inducedElliptic] (f : D.inducedElliptic → ℂ) :
    endoscopicRegularSum D f = f (A.lifts none) +
      ∑ s, (H.index i s : ℂ)⁻¹ * f (A.lifts (some s)) := by
  unfold endoscopicRegularSum
  rw [← A.lifts.sum_comp (fun q => (D.coefficient q : ℂ) * f q), Fintype.sum_option]
  simp only [A.coefficient_none, Rat.cast_one, one_mul, A.coefficient_some]

end TrivialLiftRow

/-- Vanishing and stable descent in a family closed under proper lifts. In the
second case the hypothesis at each node is the identity for the raw group value
and the full J sum. Coherence identifies the Lie sums after pullback. -/
def StableLiftDescentStatement : Prop :=
  ∀ {α : Type u} (H : StableTower.{u,v} α) (raw : α → ℂ),
    ((∀ i, raw i = 0) → ∀ i, H.stable raw i = 0) ∧
    ∀ {T : α → Type z} [∀ i, CommGroup (T i)] (D : ∀ i, EndoscopicLifts (T i))
      [∀ i, Fintype (D i).inducedElliptic] (A : ∀ i, TrivialLiftRow H i (D i))
      (V : ∀ i, EpsilonValues.{z,k} (D i)),
      (∀ i s, (V i).value ((A i).lifts (some s)) =
        (V (H.child i s)).value ((A (H.child i s)).lifts none)) →
      (∀ i, raw i = epsilonDescentSum (D i) (V i).levi (V i).d (V i).center (V i).stable) →
      ∀ i, H.stable raw i = (V i).value ((A i).lifts none)

end Langlands.Endoscopy.Weighted
