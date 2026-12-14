import Langlands.Representation.RealReductive.ZuckermanCochainEntries
import Langlands.Representation.RealReductive.BlattnerPartitionExponents

/-! # Weight levels for polynomially indexed cochains -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean Langlands.Algebra.HarishChandra Module KoszulIndex

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L V I K J : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
  {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} {t : LieSubalgebra ℂ L}

theorem finite_fibre_of_finite_weight {A : Type*} (b : Basis A ℂ V) (w : A → t →ₗ[ℂ] ℂ)
    (hb : ∀ i (X : t), π (X : L) (b i) = w i X • b i) (χ : t →ₗ[ℂ] ℂ)
    [FiniteDimensional ℂ (lieHomWeightSpace π χ)] : Finite {i // w i = χ} := by
  let f (i : {i // w i = χ}) : lieHomWeightSpace π χ :=
    ⟨b i, mem_lieHomWeightSpace.mpr (fun X => by rw [hb, i.property])⟩
  have h : LinearIndependent ℂ f := LinearIndependent.of_comp (lieHomWeightSpace π χ).subtype
    (b.linearIndependent.comp Subtype.val Subtype.val_injective)
  exact h.finite

/-- Weight bases on the Lie algebra quotient and the coefficients, with lifts of
quotient basis vectors. The coefficient index consists of exponents and a label. -/
structure CochainFrame (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (t : LieSubalgebra ℂ L)
    (I K J : Type*) where
  b : Basis I ℂ (L ⧸ t.toSubmodule)
  a : I → L
  ha : ∀ i, t.toSubmodule.mkQ (a i) = b i
  α : I → t →ₗ[ℂ] ℂ
  hb : ∀ i (Y : t), quotientAd t Y (b i) = α i Y • b i
  z : Basis ((K → ℕ) × J) ℂ V
  η : ((K → ℕ) × J) → t →ₗ[ℂ] ℂ
  hz : ∀ i (Y : t), π (Y : L) (z i) = η i Y • z i

namespace CochainFrame

variable (B : CochainFrame π t I K J) {n : ℕ}

/-- An allowed index matches the coefficient weight to the exterior weight. -/
def Allowed (x : KoszulIndex I K J) : Prop :=
  B.η (x.powers, x.label) = ∑ i ∈ x.slots, B.α i

/-- Separate the choice of exterior monomial and of coefficient with the same weight. -/
def levelEquiv (n : ℕ) : Level B.Allowed n ≃
    (Σ S : Set.powersetCard I n, {u // B.η u = ∑ i ∈ S.val, B.α i}) where
  toFun x := ⟨⟨x.val.slots, x.property.2⟩, ⟨(x.val.powers, x.val.label), x.property.1⟩⟩
  invFun y := ⟨⟨y.1.val, y.2.val.1, y.2.val.2⟩, y.2.property, y.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype I] [LinearOrder I]
  (hf : ∀ χ : t →ₗ[ℂ] ℂ, FiniteDimensional ℂ (lieHomWeightSpace π χ))

include hf in
theorem level_dimension (n : ℕ) : Finite (Level B.Allowed n) ∧
    finrank ℂ (relativeCochains π t n) = Nat.card (Level B.Allowed n) := by
  let (χ : t →ₗ[ℂ] ℂ) := hf χ
  let (χ : t →ₗ[ℂ] ℂ) := finite_fibre_of_finite_weight B.z B.η B.hz χ
  refine ⟨Finite.of_injective _ (B.levelEquiv n).injective, ?_⟩
  rw [(cochain_weight_formula π t n B.b B.α B.hb hf).2,
    Nat.card_congr (B.levelEquiv n), Nat.card_sigma]
  exact Finset.sum_congr rfl fun _ _ => (finite_weight_fibre π B.z B.η B.hz _).2

/-- Complementary exterior slots for the transposed differential. -/
def DualAllowed (x : KoszulIndex I K J) : Prop :=
  B.η (x.powers, x.label) = ∑ i ∈ x.slotsᶜ, B.α i

/-- Complementing the slots identifies a reversed level with the original level. -/
def complementEquiv {r : ℕ} (h : n + r = Fintype.card I) :
    Level B.DualAllowed r ≃ Level B.Allowed n where
  toFun x := ⟨⟨x.val.slotsᶜ, x.val.powers, x.val.label⟩, x.property.1, by
    change (x.val.slotsᶜ).card = n
    rw [Finset.card_compl, x.property.2]; omega⟩
  invFun x := ⟨⟨x.val.slotsᶜ, x.val.powers, x.val.label⟩, by
    simpa only [DualAllowed, Allowed, compl_compl] using x.property.1, by
    change (x.val.slotsᶜ).card = r
    rw [Finset.card_compl, x.property.2]; omega⟩
  left_inv x := Subtype.ext (KoszulIndex.ext (compl_compl _) rfl rfl)
  right_inv x := Subtype.ext (KoszulIndex.ext (compl_compl _) rfl rfl)

include hf in
theorem dual_level_dimension {r : ℕ} (h : n + r = Fintype.card I) :
    Finite (Level B.DualAllowed r) ∧
    finrank ℂ (relativeCochains π t n) = Nat.card (Level B.DualAllowed r) := by
  obtain ⟨_, he⟩ := B.level_dimension hf n
  exact ⟨Finite.of_injective _ (B.complementEquiv h).injective,
    he.trans (Nat.card_congr (B.complementEquiv h).symm)⟩

/-- The elementary relative cochain for an allowed monomial. -/
def column (x : Level B.Allowed n) : relativeCochains π t n :=
  slotCochain π t B.b B.α B.hb ⟨x.val.slots, x.property.2⟩ (B.z (x.val.powers, x.val.label))
    (mem_lieHomWeightSpace.mpr (fun Y => by
      have he := x.property.1
      unfold Allowed at he
      rw [B.hz, he]))

/-- The coefficient of an allowed monomial, read using the lifted tuple. -/
def row (y : Level B.Allowed n) : Dual ℂ (relativeCochains π t n) :=
  slotEntry π t B.a ⟨y.val.slots, y.property.2⟩ (B.z.coord (y.val.powers, y.val.label))

omit [Fintype I] in
theorem entry_ne_zero (x : Level B.Allowed n) (y : Level B.Allowed (n + 1))
    (hne : x.val.powers ≠ y.val.powers) :
    B.row y (cochainDifferential π t n (B.column x)) ≠ 0 ↔
      ∃ i, i ∉ x.val.slots ∧ y.val.slots = insert i x.val.slots ∧
        B.z.coord (y.val.powers, y.val.label) (π (B.a i) (B.z (x.val.powers, x.val.label))) ≠ 0 := by
  classical
  unfold row column
  apply slotEntry_differential_ne_zero π t B.b B.a B.ha B.α B.hb
  simp [Basis.coord_apply, hne]

end CochainFrame

end Langlands.RealReductive.Zuckerman
