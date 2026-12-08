import Langlands.Shimura.PEL.HarrisNormOneGroupChart

/-! # The multiplier-one open subgroup of the real norm-one slice -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open NumberField _root_.Algebra
open Set
open scoped Classical

namespace Langlands.Shimura.KottwitzReal

variable {A : Type*} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)

local notation "G₁" => normOne σ

/-- The subgroup of the absolute norm-one slice with multiplier one is open.
Its underlying set is the locus of positive multiplier on that slice. -/
def normOneMultiplierOne : OpenSubgroup G₁ where
  toSubgroup := normOneUnitary σ
  isOpen' := isOpen_normOneUnitary σ

instance normOneMultiplierOneFiniteIndex : (normOneMultiplierOne σ).toSubgroup.FiniteIndex := by
  have hrange : ((normOneMultiplier σ).range : Set ℝˣ) ⊆ {1, -1} := by
    rintro r ⟨g, rfl⟩
    rcases normOneMultiplier_eq_one_or_neg_one σ g with h | h
    · exact Set.mem_insert_iff.mpr (Or.inl (Units.ext h))
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (Units.ext h))
  let : Finite (normOneMultiplier σ).range :=
    ((Set.finite_singleton (-1 : ℝˣ)).insert 1 |>.subset hrange).to_subtype
  exact Subgroup.finiteIndex_ker (normOneMultiplier σ)

variable {E F : Type*} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [_root_.Algebra.IsQuadraticExtension E F]
  [Algebra E A] [Algebra F A] [IsScalarTower E F A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- The open multiplier-one subgroup has the Harris unitary matrix chart
for every rank and signature of the Harris datum. -/
def harrisNormOneMultiplierOneChart :
    ↥((normOneMultiplierOne D.rationalInvolution).toSubgroup) ≃ₜ*
      HarrisUnitaryGroup n (E →+* ℝ) C.distinguished :=
  D.harrisNormOneGroupChart C

end Langlands.Shimura.KottwitzReal
