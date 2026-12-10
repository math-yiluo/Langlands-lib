import Langlands.BaseChange.ParahoricOrderSlice
import Langlands.BaseChange.LieParahoricRotationVanishing
import Langlands.BaseChange.CyclicRotationColumnTest
import Langlands.Representation.Character.WeightedTest

/-! # Character reductions on determinant slices of parahoric orders -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open BushnellKutzko BushnellKutzko.SplitTypeJacquet GeneralLinear HarmonicAnalysis
  HarmonicAnalysis.Distribution Hecke Iwasawa MeasureTheory RotationCosetTables ValuativeRel
open Conductor.UnramifiedPrincipalSeries (ord valuation_eq_pow_ord)
open CyclicRotationColumnTest CyclicSteinbergRectangularParameters

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- A determinant slice test is bi-invariant under the uniform column parahoric
when every block size is a multiple of the column size. -/
theorem parahoricOrderSliceTest_mem_biInvariant_column {m r d : ℕ}
    {π : 𝒪[F]} (hπ : Irreducible π) (h : m + 1 = r * d) (hr : 0 < r)
    (B : BlockShape (m + 1)) (hB : ∀ i, r ∣ B.size i) (a : Fˣ) :
    parahoricOrderSliceTest B a ∈
      TestFunction.biInvariant (rotationParahoric hπ (columnShape h hr)).toSubgroup
        (rotationParahoric hπ (columnShape h hr)).toSubgroup := by
  have hle := columnParahoric_le hπ h hr B hB
  exact TestFunction.biInvariant_antitone hle hle
    (parahoricOrderSliceTest_mem_biInvariant B a)

/-- V.8 at the index normalization: a determinant-variant distribution kills the
slice if some block size is indivisible by the order of the scalar character. -/
def ParahoricOrderSliceTraceVanishingStatement : Prop :=
  ∀ {m r : ℕ} {π : 𝒪[F]} (hπ : Irreducible π),
    let ϖ := Units.mk0 (π : F) (coe_uniformizer_ne_zero hπ)
    ∀ (_hϖ : IsUniformizingElement (valuation F) ϖ) (ε : Fˣ →* ℂˣ),
    (∀ a : Fˣ, valuation F (a : F) = 1 → ε a = 1) →
    IsPrimitiveRoot (ε ϖ : ℂ) r →
    ∀ (B : BlockShape (m + 1)), (∃ i : Fin B.length, ¬ r ∣ B.size i) →
    ∀ D : Distribution (GeneralLinear (m + 1) F),
      (∀ g f, D (TestFunction.pullback (conjugationHomeomorph g) f) =
        (ε (determinant g) : ℂ) * D f) →
      ∀ a : Fˣ, D (parahoricOrderSliceTest B a) = 0

theorem parahoricOrderSliceTraceVanishing : ParahoricOrderSliceTraceVanishingStatement (F := F) := by
  classical
  intro m r π hπ ϖ hϖ ε hε hprim B hB D hD a
  have hprefix : ∃ j ≤ B.length, ¬ r ∣ B.startN j := by
    by_contra! h
    obtain ⟨i, hi⟩ := hB
    have hnext := h (i.val + 1) i.isLt
    rw [B.startN_succ i] at hnext
    exact hi (by simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub hnext (h i i.isLt.le))
  obtain ⟨j, hj, hj'⟩ := hprefix
  let f := TestFunction.characteristic (isClopen_parahoricOrderSlice B a)
    (isCompact_parahoricOrderSlice B a)
  have hf (x : GeneralLinear (m + 1) F) :
      f x = if InOrd (blkOf B) x.val ∧ valuation F x.val.det =
        valuation F (π : F) ^ ord hϖ a then 1 else 0 := by
    rw [TestFunction.characteristic_apply, Set.indicator_apply]
    apply if_congr ?_ rfl rfl
    change (InOrd (blkOf B) x.val ∧ valuation F x.val.det = valuation F (a : F)) ↔ _
    rw [valuation_eq_pow_ord hϖ a]
    rfl
  have hzero := lieParahoricRotationVanishing F π hπ m B (ord hϖ a) ε hε
    ⟨j, hj, fun heq => hj' (hprim.dvd_of_pow_eq_one (B.startN j) heq)⟩ D hD f hf
  change D (((J0 F (blkOf B)).relIndex (standardMaximalCompact F (m + 1)) : ℂ) • f) = 0
  rw [map_smul, hzero, smul_zero]

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

/-- An unramified determinant twist multiplies the slice trace by its scalar
on the prescribed determinant valuation. -/
theorem distribution_twist_parahoricOrderSliceTest {m : ℕ}
    [MeasurableSpace (GeneralLinear (m + 1) F)] [BorelSpace (GeneralLinear (m + 1) F)]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear (m + 1) F) V) (hρ : IsAdmissible ρ)
    (χ : Fˣ →* ℂˣ) (hχ : ∀ a : Fˣ, valuation F (a : F) = 1 → χ a = 1)
    (hloc : IsLocallyConstant fun g : GeneralLinear (m + 1) F =>
      (χ (determinant g) : ℂ))
    (htw : IsAdmissible (twist (χ.comp determinant) ρ))
    (μ : Measure (GeneralLinear (m + 1) F)) [μ.IsHaarMeasure]
    (B : BlockShape (m + 1)) (a : Fˣ) :
    Character.distribution μ (twist (χ.comp determinant) ρ) htw
        (parahoricOrderSliceTest B a) =
      (χ a : ℂ) * Character.distribution μ ρ hρ (parahoricOrderSliceTest B a) := by
  classical
  let ψ := χ.comp (determinant (n := m + 1))
  have htest : Character.weightedTest ψ hloc (parahoricOrderSliceTest B a) =
      (χ a : ℂ) • parahoricOrderSliceTest B a := by
    apply Langlands.Hecke.TestFunction.ext
    intro x
    change (χ (determinant x) : ℂ) * parahoricOrderSliceTest B a x =
      (χ a : ℂ) * parahoricOrderSliceTest B a x
    rw [parahoricOrderSliceTest_apply]
    split_ifs with hx
    · have hval : valuation F (determinant x : F) = valuation F (a : F) := hx.2
      have hu : valuation F ((determinant x / a : Fˣ) : F) = 1 := by
        rw [Units.val_div_eq_div_val, map_div₀, hval, div_self ((valuation F).ne_zero_iff.mpr a.ne_zero)]
      have h := hχ _ hu
      rw [map_div, div_eq_one] at h
      rw [h]
    · simp
  rw [Character.distribution_twist_weightedTest μ ρ hρ ψ hloc htw,
    htest, map_smul, smul_eq_mul]

end Langlands.BaseChange
