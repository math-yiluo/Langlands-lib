import Langlands.Stabilization.Local.Weighted.InducedDescent
import Langlands.Stabilization.Local.WeightedCharacters.InvariantDescent

/-! # Compact recursion on the interval above a translated point -/

noncomputable section
open Classical Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted.InductionInterval

open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer Twisted
open WeightedCharacters
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w v
variable {Λ : Type} [SemilatticeInf Λ] [OrderTop Λ] [OrderBot Λ]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Levis containing the Levi of index `k`, in order of group inclusion. -/
abbrev Above (k : Λ) := (Set.Iic k)ᵒᵈ

abbrev idx {k : Λ} (i : Above k) : Λ := (OrderDual.ofDual i).val

abbrev ambientIndex (k : Λ) : Above k := OrderDual.toDual (⟨⊥, bot_le⟩ : Set.Iic k)

/-- Relative spaces in the convention of the compact splitting formula. -/
def relative (V : GermLeviInterval Λ E Unit) (k : Λ) (i : Above k) : Submodule ℝ E :=
  V.space k ⊓ (V.space (idx i))ᗮ

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Y : Λ → SourceSpace F} {m : Λ}
    (D : InductionInterval.{w,v} Y m E) (p : rationalPoints (Y ⊤).G)
    (a : D.Param p) (r : Λ) {k : Λ}

/-- Noninvariant translated point integral, zero outside the indicated interval. -/
def translatedJ (i : Above k) : (Y (idx i)).tests.Test →ₗ[ℂ] ℂ :=
  if h : idx i ≤ r then
    let j := D.index (idx i) p ⟨r, h⟩
    let B := (D.G (idx i)).B p
    (B.ambient j).J (B.translated j (D.param (idx i) p a))
  else 0

/-- The translated invariant row before evaluating on a constant term. -/
def translatedI (i : Above k) : (Y (idx i)).tests.Q →ₗ[ℂ] ℂ :=
  if h : idx i ≤ r then
    let j := D.index (idx i) p ⟨r, h⟩
    let B := (D.G (idx i)).B p
    (B.ambient j).row (B.translated j (D.param (idx i) p a))
  else 0

/-- At the translated points use a common system of compact height slices
for the two rows. Only the noninvariant integral has a descent hypothesis. -/
def TestSplitting [Fintype Λ] [FiniteDimensional ℝ E] : Prop :=
  ∀ᶠ a in (D.G ⊥).approach p, ∀ (r k : Λ) (hr : r ≤ k), D.D.coeff false r ⊤ m k ≠ 0 →
    let A := fun i : Above k => (Y (idx i)).tests
    let V := relative D.D k
    let u := OrderDual.toDual (⟨r, hr⟩ : Set.Iic k)
    ∃ (C : CompactSystem A) (T : ConstantTerms A),
      (∀ i, T.orbital (ambientIndex k) i = D.ct (idx i)) ∧ T.Splitting V C ∧
      C.Recursion (D.translatedJ p a k) (D.translatedI p a k) ∧
      C.Recursion (D.translatedJ p a r) (D.translatedI p a r) ∧
      D.translatedJ p a r = T.onTests V u (D.translatedJ p a k)

end Langlands.Stabilization.Local.Weighted.InductionInterval
