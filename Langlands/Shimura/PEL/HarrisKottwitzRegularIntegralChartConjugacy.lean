import Langlands.Shimura.Unitary.IntegralSimilitudeConjugacy
import Langlands.Shimura.Unitary.KottwitzPrincipalSeries

/-! # Integral conjugacy of regular similitudes in unramified charts -/

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing
open Langlands.Global.AdelicFunctoriality Langlands.TraceFormula
open scoped TensorProduct NumberField

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.KottwitzUnramified.PadicCharts

variable {E K A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} {σ : SecondKindInvolution E K A}

-- Use the completion algebra structure in `chartEquiv`.
private local instance (priority := 2000) (q : Langlands.Global.FinitePlace ℚ) :
    Algebra ℚ (q.adicCompletion ℚ) :=
  HeightOneSpectrum.instAlgebraAdicCompletion (RingOfIntegers ℚ) ℚ q

/-- The chart subgroup of units whose matrix entries and inverse matrix entries are integral. -/
def chartIntegralUnits {q : Langlands.Global.FinitePlace ℚ} (φ : PlaceCharts K A q n) :
    Subgroup (q.adicCompletion ℚ ⊗[ℚ] A)ˣ :=
  ((integralMatrices K q n).comap (chartEquiv φ).toRingHom).toSubmonoid.units

omit [IsTotallyComplex K] in
theorem mem_chartIntegralUnits {q : Langlands.Global.FinitePlace ℚ}
    (φ : PlaceCharts K A q n) (u : (q.adicCompletion ℚ ⊗[ℚ] A)ˣ) :
    u ∈ chartIntegralUnits φ ↔
      chartEquiv φ (u : q.adicCompletion ℚ ⊗[ℚ] A) ∈ integralMatrices K q n ∧
      chartEquiv φ ((u⁻¹ : (q.adicCompletion ℚ ⊗[ℚ] A)ˣ) : q.adicCompletion ℚ ⊗[ℚ] A) ∈
        integralMatrices K q n :=
  Iff.rfl

variable {p : ℕ} [Fact p.Prime]
  (c : UnramifiedChart σ (rationalPrimePlace p) n)

local notation "v" => rationalPrimePlace p
local notation "M" => MatrixProduct K v n
local notation "Lw" w => adicCompletion K (Subtype.val w)
local notation "Ow" w => adicCompletionIntegers K (Subtype.val w)
local notation "Mw" w => Matrix (Fin n) (Fin n) (Lw w)
local notation "ρ" => padicMatrixInvolution σ c.charts

private theorem exists_integralCenter_sub_involution_unit (hunr : IsUnramifiedAt v K) :
    ∃ τ ∈ AlgebraInvolution.integralCenter (integralMatrixOrder p K n),
      ∃ d ∈ AlgebraInvolution.integralCenter (integralMatrixOrder p K n),
        (τ - ρ τ) * d = 1 ∧ d * (τ - ρ τ) = 1 := by
  obtain ⟨t, ht, s, hs, hts⟩ := exists_scalar_sub_involution_unit (p := p) (K := K)
    (hasFixedPlaceUnitDifference_of_isUnramifiedAt (E := E) hunr)
  let scalar (a : ∀ w : FinitePlacesAbove K v, Lw w) : M :=
    fun w => algebraMap (Lw w) (Mw w) (a w)
  have hscalar (a : ∀ w : FinitePlacesAbove K v, Lw w) (ha : ∀ w, a w ∈ Ow w) :
      scalar a ∈ AlgebraInvolution.integralCenter (integralMatrixOrder p K n) := by
    constructor
    · change scalar a ∈ integralMatrixOrder p K n
      rw [mem_integralMatrixOrder]
      intro w i j
      change (algebraMap (Lw w) (Mw w) (a w)) i j ∈ Ow w
      rw [Matrix.algebraMap_matrix_apply]
      split_ifs
      · exact ha w
      · exact zero_mem _
    · apply Subalgebra.mem_center_iff.mpr
      intro X
      funext w
      exact (Algebra.commutes (a w) (X w)).symm
  have hρt : ρ (scalar t) =
      scalar (fun w => completedConj (E := E) w (t (placeConj (E := E) v w))) :=
    funext (padicMatrixInvolution_scalars σ c.charts t)
  refine ⟨scalar t, hscalar t ht, scalar s, hscalar s hs, ?_, ?_⟩
  · rw [hρt]
    funext w
    simp only [scalar, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, ← map_sub, ← map_mul, hts w,
      map_one]
  · rw [hρt]
    funext w
    simp only [scalar, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, ← map_sub, ← map_mul]
    rw [mul_comm, hts w, map_one]

/-- In the unramified matrix chart, integral ambient conjugates of equal central multiplier
are conjugate by an integral unitary unit when the first is integral regular. -/
theorem exists_unitary_integralMatrixUnits_conj_eq_of_same_multiplier
    (hunr : IsUnramifiedAt v K) {g₁ g₂ : Mˣ}
    (hreg : IsIntegralRegular g₁) (hg₂ : g₂ ∈ integralMatrixUnits p K n)
    (hcentral : (((ρ).units g₁ * g₁ : Mˣ) : M) ∈ Subalgebra.center ℤ_[p] M)
    (hmult : (ρ).units g₂ * g₂ = (ρ).units g₁ * g₁)
    {x : Mˣ} (hx : x⁻¹ * g₁ * x = g₂) :
    ∃ u ∈ (ρ).unitary, u ∈ integralMatrixUnits p K n ∧ u⁻¹ * g₁ * u = g₂ := by
  have : Finite (ResidueField ℤ_[p]) :=
    Finite.of_equiv _ (PadicInt.residueField (p := p)).symm.toEquiv
  have : Module.Finite ℤ_[p] (integralMatrixOrder p K n) :=
    Module.Finite.iff_fg.mpr (integralMatrixOrder_fg p K n)
  have hg₁ : g₁ ∈ integralMatrixUnits p K n := by
    rw [mem_integralMatrixUnits]
    exact ⟨fun w => (hreg w).choose.1, fun w => (hreg w).choose.2⟩
  obtain ⟨τ, hτ, d, hd, hτd, hdτ⟩ := exists_integralCenter_sub_involution_unit c hunr
  exact AlgebraInvolution.exists_unitary_subalgebraUnits_conj_eq_of_same_multiplier
    hg₁ hg₂ hcentral hmult (isTwistedCosetCondition_integralMatrixUnits hreg)
    (fun _ _ _ _ ha hb => commute_of_isIntegralRegular hreg ha hb)
    (fun _ => padicMatrixInvolution_mem_integralMatrixOrder σ c)
    (RingEquiv.refl ℤ_[p]) (fun a => by
      rw [RingEquiv.refl_apply, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] M,
        AlgebraInvolution.apply_algebraMap])
    hτ hd hτd hdτ hx

local notation "Qp" => (v).adicCompletion ℚ
local notation "B" => Qp ⊗[ℚ] A
local notation "σp" => σ.rationalInvolution.baseChange Qp
local notation "e" => chartEquiv c.charts
local notation "eu" => Units.mapEquiv (e).toMulEquiv

theorem mem_chartIntegralUnits_iff_integralMatrixUnits (u : Bˣ) :
    u ∈ chartIntegralUnits c.charts ↔ eu u ∈ integralMatrixUnits p K n := by
  rw [mem_chartIntegralUnits, mem_integralMatrixUnits]
  rfl

set_option maxRecDepth 1024 in
/-- The chart conjugacy transported to the rational completion algebra. A shared
rational local multiplier and ambient conjugacy give a unitary conjugator whose
chart coordinates and inverse are integral. -/
theorem exists_unitary_chartIntegral_conj_eq_of_same_multiplier
    (hunr : IsUnramifiedAt v K) {g₁ g₂ : Bˣ}
    (hreg : IsIntegralRegular (eu g₁)) (hg₂ : g₂ ∈ chartIntegralUnits c.charts)
    (m : Qp) (hm₁ : ((σp).units g₁ * g₁ : Bˣ).val = algebraMap Qp B m)
    (hm₂ : ((σp).units g₂ * g₂ : Bˣ).val = algebraMap Qp B m)
    (hconj : IsConj g₁ g₂) :
    ∃ u ∈ (σp).unitary, u ∈ chartIntegralUnits c.charts ∧ u⁻¹ * g₁ * u = g₂ := by
  have he (b : B) : ρ (e b) = e (σp b) := by
    rw [padicMatrixInvolution_eq_transportedInvolution, transportedInvolution,
      RingEquiv.symm_apply_apply]
  have hmap (g : Bˣ) : (ρ).units (eu g) * eu g = eu ((σp).units g * g) := by
    apply Units.ext
    change ρ (e (g : B)) * e (g : B) = e (σp (g : B) * (g : B))
    rw [he, map_mul]
  have hcentral : (((ρ).units (eu g₁) * eu g₁ : Mˣ) : M) ∈ Subalgebra.center ℤ_[p] M := by
    rw [hmap]
    change e (((σp).units g₁ * g₁ : Bˣ) : B) ∈ Subalgebra.center ℤ_[p] M
    rw [hm₁]
    apply Subalgebra.mem_center_iff.mpr
    intro X
    funext w
    change X w * e (algebraMap Qp B m) w = e (algebraMap Qp B m) w * X w
    rw [chartEquiv_algebraMap]
    exact (Algebra.commutes _ (X w)).symm
  have hmult : (ρ).units (eu g₂) * eu g₂ = (ρ).units (eu g₁) * eu g₁ := by
    rw [hmap, hmap]
    exact congrArg eu (Units.ext (hm₂.trans hm₁.symm))
  obtain ⟨x, hx⟩ := isConj_iff.1 ((eu).toMonoidHom.map_isConj hconj)
  obtain ⟨u, hu, huR, h⟩ := exists_unitary_integralMatrixUnits_conj_eq_of_same_multiplier
    c hunr hreg ((mem_chartIntegralUnits_iff_integralMatrixUnits c _).mp hg₂)
    hcentral hmult (x := x⁻¹) (by simpa using hx)
  have hu' := AlgebraInvolution.map_mem_unitary_of_intertwining ρ σp (e).symm
    (fun b => by
      apply (e).injective
      rw [RingEquiv.apply_symm_apply, ← he, RingEquiv.apply_symm_apply]) hu
  refine ⟨(eu).symm u, hu', ?_, ?_⟩
  · rwa [mem_chartIntegralUnits_iff_integralMatrixUnits, MulEquiv.apply_symm_apply]
  · apply (eu).injective
    simpa only [map_mul, map_inv, MulEquiv.apply_symm_apply] using h

end Langlands.Shimura.KottwitzUnramified.PadicCharts
