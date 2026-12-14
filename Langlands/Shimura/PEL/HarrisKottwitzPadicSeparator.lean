import Langlands.Shimura.PEL.HarrisKottwitzRegularOrder
import Langlands.Shimura.PEL.HarrisKottwitzCentralSeparator
import Langlands.Shimura.Unitary.PadicUnitaryUnramifiedCoset

/-! # A central separator in the unramified reference lattice -/

noncomputable section
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField TensorProduct Langlands.Shimura.KottwitzUnramified.PadicCharts

namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod

open Langlands.Global.AdelicFunctoriality KottwitzUnramified KottwitzUnramified.PadicCharts

variable {p : ℕ} [Fact p.Prime] {E K A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (charts : PlaceCharts K A (rationalPrimePlace p) n) (σ : SecondKindInvolution E K A)

local notation "v" => rationalPrimePlace p
local notation "B" => (ℚ_[p] ⊗[ℚ] A)
local notation "M" => MatrixProduct K v n
local notation "S" => integralMatrixOrder p K n
local notation "ε" => padicMatrixChart charts
local notation "τ" => σ.rationalInvolution.baseChange ℚ_[p]
local notation "Lw" w => adicCompletion K (Subtype.val w)
local notation "Ow" w => adicCompletionIntegers K (Subtype.val w)
local notation "Mw" w => Matrix (Fin n) (Fin n) (Lw w)
local notation "bar" => placeConj (E := E) v

set_option maxHeartbeats 600000 in
/-- Central scalar families separate conjugates in the right order of any
lattice stable under the full integral matrix order on the left. -/
theorem nonempty_padicSeparator (hunr : IsUnramifiedAt v K)
    (Λ : Submodule ℤ_[p] B) (hstable : ∀ a : B, ε a ∈ S → ∀ x ∈ Λ, a * x ∈ Λ) :
    Nonempty (CentralSeparator (regularOrder Λ) (integralAdjoint ℤ_[p] τ)) := by
  obtain ⟨t, ht, s, hs, hts⟩ := exists_scalar_sub_involution_unit (p := p) (K := K)
    (hasFixedPlaceUnitDifference_of_isUnramifiedAt (E := E) hunr)
  let scalar := fun u : ∀ w : FinitePlacesAbove K v, Lw w =>
    (fun w => algebraMap (Lw w) (Mw w) (u w) : M)
  have cen (u : ∀ w : FinitePlacesAbove K v, Lw w) (x : B) :
      Commute ((ε).symm (scalar u)) x := by
    apply (ε).injective
    rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
    exact funext fun w => Algebra.commutes (u w) ((ε x) w)
  have mem (u : ∀ w : FinitePlacesAbove K v, Lw w) (hu : ∀ w, u w ∈ Ow w) :
      (ε).symm (scalar u) ∈ regularOrder Λ := by
    intro x hx
    rw [← (cen u x).eq]
    refine hstable _ ?_ _ hx
    rw [AlgEquiv.apply_symm_apply, mem_integralMatrixOrder]
    intro w i j
    unfold scalar
    rw [Matrix.algebraMap_matrix_apply]
    split_ifs
    · exact hu w
    · exact zero_mem _
  let a := (ε).symm (scalar t)
  let b := (ε).symm (scalar s)
  let t' := fun w => completedConj (E := E) w (t (bar w))
  have e : ε (τ a) = scalar t' := funext (padicMatrixInvolution_scalars σ charts t)
  have ha : τ a ∈ regularOrder Λ := by
    rw [← (ε).symm_apply_apply (τ a), e]
    exact mem t' (fun w => (completedConj_integral w _).mpr (ht _))
  have hi : (a - τ a) * b = 1 := by
    apply (ε).injective
    rw [map_mul, map_sub, e, map_one]
    unfold a b
    rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    funext w
    simp only [scalar, t', Pi.mul_apply, Pi.sub_apply, Pi.one_apply, ← map_sub, ← map_mul,
      hts w, map_one]
  let d : Bˣ := ⟨a - τ a, b, hi, (cen s _).eq.trans hi⟩
  exact ⟨⟨a, mem t ht, cen t, d, rfl, (regularOrder Λ).sub_mem (mem t ht) ha, mem s hs⟩⟩

/-- Choose a central separator in the reference right order. -/
def padicSeparator (hunr : IsUnramifiedAt v K) (Λ : Submodule ℤ_[p] B)
    (hstable : ∀ a : B, ε a ∈ S → ∀ x ∈ Λ, a * x ∈ Λ) :
    CentralSeparator (regularOrder Λ) (integralAdjoint ℤ_[p] τ) :=
  (nonempty_padicSeparator charts σ hunr Λ hstable).some

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
