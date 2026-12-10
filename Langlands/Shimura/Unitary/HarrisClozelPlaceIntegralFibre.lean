import Langlands.Shimura.Unitary.HarrisClozelPlaceStableFibreMatching
import Langlands.Shimura.Unitary.HarrisClozelUnitaryFibreCoset
import Langlands.Shimura.Unitary.PadicUnitaryUnramifiedCoset
import Langlands.Shimura.Unitary.PadicTwistedChartCoset
import Langlands.TraceFormula.UnitarySubalgebraCoset

/-! # Integral points of a regular norm fibre at almost all places

Let `a ∈ Aˣ` be unitary with separable reduced characteristic polynomial. At all but finitely
many finite places `q` of `ℚ`:

* every `x ∈ G_ℚ(ℚ_q)` with `x⁻¹ (1 ⊗ a) x` in the good level is `c k` with `c` commuting with
  `1 ⊗ a` and `k` in the good level;
* any two points of the good level of `G_ℚ(ℚ_q)` with twisted norm `1 ⊗ a` are twisted conjugate
  by an element of the good level;
* any two points of the good level of `G₀(ℚ_q)` whose images are conjugate in `G_ℚ(ℚ_q)` to
  `1 ⊗ a` are conjugate by an element of the good level of `G₀(ℚ_q)`.

These three conditions form `IsPlaceIntegralFibre`. The last two come from two lemmas on an
algebra with involution and a finite integral subalgebra over a complete local ring, in which
every fixed unit of the integral centralizer is a norm, applied in the matrix charts at a prime
unramified in the CM field. See `HarrisClozelPlaceIntegralFibre.md`. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Filter Polynomial
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme Langlands.TraceFormula Langlands.CentralSimple
open scoped TensorProduct CategoryTheory.MonObj NumberField

namespace Langlands.Shimura.AlgebraInvolution

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {σ : AlgebraInvolution k A}

/-- A unit whose twisted norm `y σ(y)⁻¹` is a unitary `g` commutes with `g`. -/
theorem commute_of_twistedNorm_eq_of_mem_unitary {g y : Aˣ} (hg : g ∈ σ.unitary)
    (hy : σ.twistedNorm y = g) : Commute y g := by
  have hfix : σ.units g⁻¹ = g := by
    have h := hg
    change g = σ.units g⁻¹ at h
    exact h.symm
  have hg' : g = y * (σ.units y)⁻¹ := by
    rw [← hy]
    change y * σ.units y⁻¹ = _
    rw [σ.units_inv]
  have hσg : σ.units g⁻¹ = (σ.units y)⁻¹ * y := by
    rw [hg', mul_inv_rev, inv_inv, σ.units_mul, σ.units_units, σ.units_inv]
  have hc : Commute y (σ.units y)⁻¹ := by
    have h : (σ.units y)⁻¹ * y = y * (σ.units y)⁻¹ := by rw [← hσg, hfix, hg']
    exact h.symm
  rw [hg']
  exact (Commute.refl y).mul_right hc

variable {O : Type*} [CommRing O] [Algebra O A] {R : Subalgebra O A}
  [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [Finite (IsLocalRing.ResidueField O)] [Module.Finite O R]

/-- **Integral points of a twisted norm fibre.** Let `O` be a complete noetherian local ring with
finite residue field, `R` a finite `O`-subalgebra of `A` preserved by `σ`, and `g ∈ U` such that
elements of `R` commuting with `g` commute with each other. Suppose `σ(a · 1) = c(a) · 1` for a
ring automorphism `c` of `O`, and some `τ ∈ R ∩ Z(g)` has `τ - σ(τ)` invertible in `R`. Then two
units `y, y'` of `R` with `y σ(y)⁻¹ = y' σ(y')⁻¹ = g` satisfy `y' = l⁻¹ y σ(l)⁻¹` for a unit `l`
of `R`. -/
theorem exists_subalgebraUnits_twistedConj_eq {g : Aˣ} (hg : g ∈ σ.unitary)
    (hcomm : ∀ x ∈ R, ∀ y ∈ R, Commute (g : A) x → Commute (g : A) y → Commute x y)
    (hσR : ∀ x ∈ R, σ x ∈ R) (c : O ≃+* O)
    (hc : ∀ a : O, σ (algebraMap O A a) = algebraMap O A (c a))
    {τ d : A} (hτ : τ ∈ subalgebraCentralizer R (g : A)) (hd : d ∈ R)
    (hτd : (τ - σ τ) * d = 1) (hdτ : d * (τ - σ τ) = 1)
    {y y' : Aˣ} (hy : y ∈ subalgebraUnits R) (hy' : y' ∈ subalgebraUnits R)
    (hyN : σ.twistedNorm y = g) (hy'N : σ.twistedNorm y' = g) :
    ∃ l ∈ subalgebraUnits R, l⁻¹ * y * σ.inverseUnits l = y' := by
  have hyc := commute_of_twistedNorm_eq_of_mem_unitary hg hyN
  have hy'c := commute_of_twistedNorm_eq_of_mem_unitary hg hy'N
  have hyR := mem_subalgebraUnits.1 hy
  have hy'R := mem_subalgebraUnits.1 hy'
  have hyy' : Commute y y' :=
    Units.ext (hcomm _ hyR.1 _ hy'R.1 hyc.symm.units_val hy'c.symm.units_val).eq
  have huZ : y⁻¹ * y' ∈ twistedCentralizer (MonoidHom.id Aˣ) g := by
    rw [mem_twistedCentralizer, MonoidHom.id_apply]
    have hcu : Commute (y⁻¹ * y') g := hyc.inv_left.mul_left hy'c
    rw [mul_assoc, ← hcu.eq, inv_mul_cancel_left]
  have huK : y⁻¹ * y' ∈ subalgebraUnits R := mul_mem (inv_mem hy) hy'
  have e1 : (σ.units y)⁻¹ = y⁻¹ * g := by
    rw [← hyN]
    change _ = y⁻¹ * (y * σ.units y⁻¹)
    rw [inv_mul_cancel_left, σ.units_inv]
  have e2 : σ.units y' = g⁻¹ * y' := by
    rw [← hy'N]
    change _ = (y' * σ.units y'⁻¹)⁻¹ * y'
    rw [σ.units_inv, mul_inv_rev, inv_inv, inv_mul_cancel_right]
  have hfix : σ.units (y⁻¹ * y') = y⁻¹ * y' := by
    have hc1 : Commute g⁻¹ (y' * y⁻¹) := (hy'c.symm.mul_right hyc.symm.inv_right).inv_left
    calc σ.units (y⁻¹ * y') = g⁻¹ * y' * (y⁻¹ * g) := by
          rw [σ.units_mul, σ.units_inv, e2, e1]
      _ = g⁻¹ * (y' * y⁻¹) * g := by group
      _ = y' * y⁻¹ * g⁻¹ * g := by rw [hc1.eq]
      _ = y' * y⁻¹ := by group
      _ = y⁻¹ * y' := hyy'.inv_left.eq.symm
  obtain ⟨w, hwZ, hwR, hw⟩ :=
    exists_norm_of_mem_subalgebraUnits hg hcomm hσR c hc hτ hd hτd hdτ _ huZ huK hfix
  have hgw : Commute (g : A) (w : A) := val_mul_eq_of_mem_twistedCentralizer hwZ
  have hgσw : Commute (g : A) ((σ.units w : Aˣ) : A) :=
    val_mul_eq_of_mem_twistedCentralizer (units_mem_twistedCentralizer_of_mem_unitary hg hwZ)
  have hwRm := mem_subalgebraUnits.1 hwR
  have cwy : Commute w y := Units.ext (hcomm _ hwRm.1 _ hyR.1 hgw hyc.symm.units_val).eq
  have cws : Commute w (σ.units w) := Units.ext (hcomm _ hwRm.1 _ (hσR _ hwRm.1) hgw hgσw).eq
  refine ⟨w⁻¹, inv_mem hwR, ?_⟩
  have hy'eq : y' = y * (σ.units w * w) := by rw [← hw, mul_inv_cancel_left]
  calc w⁻¹⁻¹ * y * σ.inverseUnits w⁻¹ = w * y * σ.units w := by
        change w⁻¹⁻¹ * y * σ.units w⁻¹⁻¹ = _
        rw [inv_inv]
    _ = y * w * σ.units w := by rw [cwy.eq]
    _ = y * (σ.units w * w) := by rw [mul_assoc, cws.eq]
    _ = y' := hy'eq.symm

/-- **Integral points of a stable conjugacy class of the unitary group.** Under the hypotheses of
`exists_subalgebraUnits_twistedConj_eq` for `g₁ ∈ U`, suppose also that every `x ∈ Aˣ` with
`x⁻¹ g₁ x ∈ R^×` lies in `Z(g₁) R^×`. If `g₂ ∈ U ∩ R^×` is `x⁻¹ g₁ x` for some `x ∈ Aˣ`, then
`g₂ = k⁻¹ g₁ k` for some `k ∈ U ∩ R^×`. -/
theorem exists_unitary_subalgebraUnits_conj_eq {g₁ g₂ : Aˣ} (hg₁ : g₁ ∈ σ.unitary)
    (hg₂ : g₂ ∈ σ.unitary)
    (hK : IsTwistedCosetCondition (MonoidHom.id Aˣ) g₁ (subalgebraUnits R : Set Aˣ))
    (hcomm : ∀ x ∈ R, ∀ y ∈ R, Commute (g₁ : A) x → Commute (g₁ : A) y → Commute x y)
    (hσR : ∀ x ∈ R, σ x ∈ R) (c : O ≃+* O)
    (hc : ∀ a : O, σ (algebraMap O A a) = algebraMap O A (c a))
    {τ d : A} (hτ : τ ∈ subalgebraCentralizer R (g₁ : A)) (hd : d ∈ R)
    (hτd : (τ - σ τ) * d = 1) (hdτ : d * (τ - σ τ) = 1)
    (hg₂R : g₂ ∈ subalgebraUnits R) {x : Aˣ} (hx : x⁻¹ * g₁ * x = g₂) :
    ∃ k ∈ σ.unitary, k ∈ subalgebraUnits R ∧ k⁻¹ * g₁ * k = g₂ := by
  obtain ⟨z, hz, k, hk, rfl⟩ := hK x (by rw [MonoidHom.id_apply, hx]; exact hg₂R)
  have hzg : z⁻¹ * g₁ * z = g₁ := by
    rw [mem_twistedCentralizer, MonoidHom.id_apply] at hz
    exact hz
  have hkg : k⁻¹ * g₁ * k = g₂ := by
    rw [← hx, show (z * k)⁻¹ * g₁ * (z * k) = k⁻¹ * (z⁻¹ * g₁ * z) * k by group, hzg]
  have hσ1 : σ.units g₁ = g₁⁻¹ := σ.units_eq_inv_of_mem_unitary hg₁
  have hσ2 : σ.units g₂ = g₂⁻¹ := σ.units_eq_inv_of_mem_unitary hg₂
  have hσK : ∀ g ∈ subalgebraUnits R, σ.units g ∈ subalgebraUnits R := fun g hg => by
    rw [mem_subalgebraUnits] at hg ⊢
    refine ⟨hσR _ hg.1, ?_⟩
    rw [← σ.units_inv]
    exact hσR _ hg.2
  have huZ : k * σ.units k ∈ twistedCentralizer (MonoidHom.id Aˣ) g₁ := by
    rw [mem_twistedCentralizer, MonoidHom.id_apply]
    have E := congrArg σ.units hkg
    rw [σ.units_mul, σ.units_mul, σ.units_inv, hσ1, hσ2, ← hkg] at E
    calc (k * σ.units k)⁻¹ * g₁ * (k * σ.units k)
        = (σ.units k)⁻¹ * ((k⁻¹ * g₁ * k)⁻¹)⁻¹ * σ.units k := by group
      _ = (σ.units k)⁻¹ * (σ.units k * (g₁⁻¹ * (σ.units k)⁻¹))⁻¹ * σ.units k := by rw [← E]
      _ = g₁ := by group
  have huK : k * σ.units k ∈ subalgebraUnits R := mul_mem hk (hσK k hk)
  have hufix : σ.units (k * σ.units k)⁻¹ = (k * σ.units k)⁻¹ := by
    rw [σ.units_inv, σ.units_mul, σ.units_units]
  obtain ⟨w, hwZ, hwR, hw⟩ := exists_norm_of_mem_subalgebraUnits hg₁ hcomm hσR c hc hτ hd hτd
    hdτ _ (inv_mem huZ) (inv_mem huK) hufix
  have hwg : w⁻¹ * g₁ * w = g₁ := by
    rw [mem_twistedCentralizer, MonoidHom.id_apply] at hwZ
    exact hwZ
  refine ⟨w * k, ?_, mul_mem hwR hk, ?_⟩
  · rw [mem_unitary_iff]
    have h1 : (w * k) * σ.units (w * k) = 1 := by
      rw [σ.units_mul]
      calc w * k * (σ.units k * σ.units w) = w * (k * σ.units k) * σ.units w := by group
        _ = w * (σ.units w * w)⁻¹ * σ.units w := by rw [← hw, inv_inv]
        _ = 1 := by group
    exact congrArg Units.val h1
  · calc (w * k)⁻¹ * g₁ * (w * k) = k⁻¹ * (w⁻¹ * g₁ * w) * k := by group
      _ = k⁻¹ * g₁ * k := by rw [hwg]
      _ = g₂ := hkg

end Langlands.Shimura.AlgebraInvolution

namespace Langlands.Shimura.KottwitzUnramified.PadicCharts

open IsDedekindDomain.HeightOneSpectrum

section ChartIntegral

variable {p : ℕ} [Fact p.Prime] {K E A : Type*} [Field K] [NumberField K] {n : ℕ}
  [Field E] [NumberField E] [IsTotallyReal E] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  (σ : SecondKindInvolution E K A)
  (φ : PlaceCharts K A (rationalPrimePlace p) n)

local notation "v" => rationalPrimePlace p
local notation "M" => MatrixProduct K v n
local notation "Lw" w => adicCompletion K (Subtype.val w)
local notation "Ow" w => adicCompletionIntegers K (Subtype.val w)
local notation "Mw" w => Matrix (Fin n) (Fin n) (Lw w)
local notation "bar" => placeConj (E := E) v
local notation "ρ" => padicMatrixInvolution σ φ

/-- If every conjugation-fixed place above `p` carries an integral `a` with `a - ā` a unit, then
for every `g` there is an integral central `τ` commuting with `g` such that `τ - ρ(τ)` is a unit
of the integral order. -/
theorem exists_central_sub_involution_unit
    (hfixed : ∀ (w : FinitePlacesAbove K v) (hw : bar w = w),
      ∃ a ∈ Ow w, ∃ b ∈ Ow w, (a - completedConjTo w w hw a) * b = 1) (g : M) :
    ∃ τ ∈ subalgebraCentralizer (integralMatrixOrder p K n) g, ∃ d ∈ integralMatrixOrder p K n,
      (τ - ρ τ) * d = 1 ∧ d * (τ - ρ τ) = 1 := by
  obtain ⟨t, ht, s, hsO, hst⟩ := exists_scalar_sub_involution_unit (p := p) (K := K) hfixed
  let τ : M := fun w => algebraMap (Lw w) (Mw w) (t w)
  let d : M := fun w => algebraMap (Lw w) (Mw w) (s w)
  have hρτ : ρ τ = fun w => algebraMap (Lw w) (Mw w) (completedConj (E := E) w (t (bar w))) :=
    funext (padicMatrixInvolution_scalars σ φ t)
  have hscalar : ∀ u : ∀ w : FinitePlacesAbove K v, Lw w, (∀ w, u w ∈ Ow w) →
      (fun w => algebraMap (Lw w) (Mw w) (u w) : M) ∈ integralMatrixOrder p K n := by
    intro u hu
    rw [mem_integralMatrixOrder]
    intro w i j
    rw [Matrix.algebraMap_matrix_apply]
    split_ifs
    · exact hu w
    · exact zero_mem _
  refine ⟨τ, ?_, d, hscalar s hsO, ?_, ?_⟩
  · rw [mem_subalgebraCentralizer]
    refine ⟨hscalar t ht, ?_⟩
    funext w
    exact (Algebra.commutes (t w) (g w)).symm
  · rw [hρτ]
    funext w
    simp only [τ, d, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, ← map_sub, ← map_mul, hst w,
      map_one]
  · rw [hρτ]
    funext w
    simp only [τ, d, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, ← map_sub, ← map_mul]
    rw [mul_comm, hst w, map_one]

/-- **Integral points of a twisted norm fibre in the charts.** Suppose `ρ` preserves the integral
order and every conjugation-fixed place above `p` carries an integral `a` with `a - ā` a unit. Let
`g ∈ U` be integral regular. Two integral units `y, y'` with `y ρ(y)⁻¹ = y' ρ(y')⁻¹ = g` satisfy
`y' = l⁻¹ y ρ(l)⁻¹` for an integral unit `l`. -/
theorem exists_integralMatrixUnits_twistedConj_eq
    (hstable : ∀ X ∈ integralMatrixOrder p K n, ρ X ∈ integralMatrixOrder p K n)
    (hfixed : ∀ (w : FinitePlacesAbove K v) (hw : bar w = w),
      ∃ a ∈ Ow w, ∃ b ∈ Ow w, (a - completedConjTo w w hw a) * b = 1)
    {g : Mˣ} (hg : g ∈ (ρ).unitary) (hreg : IsIntegralRegular g)
    {y y' : Mˣ} (hy : y ∈ integralMatrixUnits p K n) (hy' : y' ∈ integralMatrixUnits p K n)
    (hyN : (ρ).twistedNorm y = g) (hy'N : (ρ).twistedNorm y' = g) :
    ∃ l ∈ integralMatrixUnits p K n, l⁻¹ * y * (ρ).inverseUnits l = y' := by
  have : Finite (IsLocalRing.ResidueField ℤ_[p]) :=
    Finite.of_equiv _ (PadicInt.residueField (p := p)).symm.toEquiv
  have : Module.Finite ℤ_[p] (integralMatrixOrder p K n) :=
    Module.Finite.iff_fg.mpr (integralMatrixOrder_fg p K n)
  obtain ⟨τ, hτ, d, hd, hτd, hdτ⟩ := exists_central_sub_involution_unit σ φ hfixed (g : M)
  exact AlgebraInvolution.exists_subalgebraUnits_twistedConj_eq (O := ℤ_[p]) hg
    (fun x _ y _ hx hy => commute_of_isIntegralRegular hreg hx hy) hstable
    (RingEquiv.refl ℤ_[p])
    (fun a => by
      rw [RingEquiv.refl_apply, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] M,
        AlgebraInvolution.apply_algebraMap])
    hτ hd hτd hdτ hy hy' hyN hy'N

/-- **Integral points of a conjugacy class of the unitary group in the charts.** Under the
hypotheses of `exists_integralMatrixUnits_twistedConj_eq`, let `g₁ ∈ U` be integral regular and
`g₂ ∈ U` an integral unit with `g₂ = x⁻¹ g₁ x` for some unit `x`. Then `g₂ = k⁻¹ g₁ k` for some
integral unit `k ∈ U`. -/
theorem exists_unitary_integralMatrixUnits_conj_eq
    (hstable : ∀ X ∈ integralMatrixOrder p K n, ρ X ∈ integralMatrixOrder p K n)
    (hfixed : ∀ (w : FinitePlacesAbove K v) (hw : bar w = w),
      ∃ a ∈ Ow w, ∃ b ∈ Ow w, (a - completedConjTo w w hw a) * b = 1)
    {g₁ g₂ : Mˣ} (hg₁ : g₁ ∈ (ρ).unitary) (hg₂ : g₂ ∈ (ρ).unitary)
    (hreg : IsIntegralRegular g₁) (hg₂R : g₂ ∈ integralMatrixUnits p K n) {x : Mˣ}
    (hx : x⁻¹ * g₁ * x = g₂) :
    ∃ k ∈ (ρ).unitary, k ∈ integralMatrixUnits p K n ∧ k⁻¹ * g₁ * k = g₂ := by
  have : Finite (IsLocalRing.ResidueField ℤ_[p]) :=
    Finite.of_equiv _ (PadicInt.residueField (p := p)).symm.toEquiv
  have : Module.Finite ℤ_[p] (integralMatrixOrder p K n) :=
    Module.Finite.iff_fg.mpr (integralMatrixOrder_fg p K n)
  obtain ⟨τ, hτ, d, hd, hτd, hdτ⟩ := exists_central_sub_involution_unit σ φ hfixed (g₁ : M)
  exact AlgebraInvolution.exists_unitary_subalgebraUnits_conj_eq (O := ℤ_[p]) hg₁ hg₂
    (isTwistedCosetCondition_integralMatrixUnits hreg)
    (fun x _ y _ hx hy => commute_of_isIntegralRegular hreg hx hy) hstable
    (RingEquiv.refl ℤ_[p])
    (fun a => by
      rw [RingEquiv.refl_apply, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] M,
        AlgebraInvolution.apply_algebraMap])
    hτ hd hτd hdτ hg₂R hx

end ChartIntegral

end Langlands.Shimura.KottwitzUnramified.PadicCharts

namespace Langlands.Shimura.HarrisClozel

open KottwitzUnramified KottwitzUnramified.PadicCharts CentralSimpleUnitaryData
open UnitaryFundamentalLemma

section PlaceIntegral

variable {E F A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A] [FiniteDimensional F A]
  [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "GQ" => divisionRationalGroup D
local notation "G₀" => D.rationalUnitaryGroupScheme

/-- If the matrix coordinates of a conjugate `g⁻¹ (1 ⊗ a) g` in `G_ℚ(ℚ_p)` are integral units,
and the discriminant `r` of the reduced characteristic polynomial of `a` is nonzero with `r⁻¹`
integral at every place above `p`, then these coordinates are integral regular. -/
theorem isIntegralRegular_divisionRationalChartUnits_conj {p : ℕ} [Fact p.Prime]
    (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n) (a : Aˣ)
    (g : PlaceGroupPoints ℚ GQ (.inr (rationalPrimePlace p)))
    (hmem : divisionRationalChartUnits D c
      (g⁻¹ * divisionRationalLocalPoint D (.inr (rationalPrimePlace p)) a * g) ∈ linearLevel F n p)
    (hr0 : (reducedCharpoly F A (a : A)).resultant (derivative (reducedCharpoly F A (a : A))) ≠ 0)
    (hrq : ∀ w : FinitePlacesAbove F (rationalPrimePlace p),
      algebraMap F (w.1.adicCompletion F)
        ((reducedCharpoly F A (a : A)).resultant (derivative (reducedCharpoly F A (a : A))))⁻¹ ∈
          w.1.adicCompletionIntegers F) :
    IsIntegralRegular (divisionRationalChartUnits D c
      (g⁻¹ * divisionRationalLocalPoint D (.inr (rationalPrimePlace p)) a * g)) := by
  intro w
  rw [linearLevel_eq_integralMatrixUnits, mem_integralMatrixUnits] at hmem
  refine ⟨⟨fun i j => hmem.1 w i j, fun i j => hmem.2 w i j⟩, ?_⟩
  apply separable_charpoly_integralMatrixOf
  · rw [charpoly_divisionRationalChartUnits_conj D c a g w,
      resultant_derivative_map (algebraMap F (w.1.adicCompletion F)).injective]
    exact (_root_.map_ne_zero _).mpr hr0
  · rw [charpoly_divisionRationalChartUnits_conj D c a g w,
      resultant_derivative_map (algebraMap F (w.1.adicCompletion F)).injective, ← map_inv₀]
    exact hrq w

/-- **The conjugation coset condition at almost all places.** Let `a ∈ Aˣ` be regular. At all
but finitely many finite places `q` of `ℚ`, the point `1 ⊗ a` of `G_ℚ(ℚ_q)` lies in the good level
and every `x` with `x⁻¹ (1 ⊗ a) x` in the good level is `c k` with `c` commuting with `1 ⊗ a` and
`k` in the good level. -/
theorem eventually_isTwistedCosetCondition_id_divisionGoodLevels
    (a : Aˣ) (hreg : JacquetLanglands.IsRegular F A a) :
    ∀ᶠ q : Global.FinitePlace ℚ in cofinite,
      divisionRationalLocalPoint D (.inr q) a ∈ divisionGoodLevels D (.inr q) ∧
        IsTwistedCosetCondition (MonoidHom.id _) (divisionRationalLocalPoint D (.inr q) a)
          (divisionGoodLevels D (.inr q) : Set (PlaceGroupPoints ℚ GQ (.inr q))) := by
  set r := (reducedCharpoly F A (a : A)).resultant (derivative (reducedCharpoly F A (a : A)))
  have hr0 : r ≠ 0 := resultant_derivative_ne_zero (reducedCharpoly_monic F A _) hreg
  have hr := eventually_all_placesAbove (eventually_integralCoefficients r⁻¹)
  filter_upwards [eventually_isDivisionGoodPlace D,
    eventually_divisionRationalLocalPoint_mem_divisionGoodLevels D a, hr] with q hq hmem hrq
  refine ⟨hmem, ?_⟩
  obtain ⟨p, _, rfl⟩ := exists_eq_rationalPrimePlace q
  set c := divisionGoodChart D hq
  rw [divisionGoodLevels_of_isDivisionGoodPlace D hq] at hmem ⊢
  have hδ := (mem_divisionRationalChartLevel_iff_linearLevel D c _).mp hmem
  have hγ := isIntegralRegular_divisionRationalChartUnits_conj D c a 1
    (by rwa [inv_one, one_mul, mul_one]) hr0 hrq
  rw [inv_one, one_mul, mul_one] at hγ
  have hset : (divisionRationalChartLevel D c :
      Set (PlaceGroupPoints ℚ GQ (.inr (rationalPrimePlace p)))) =
      divisionRationalChartUnits D c ⁻¹' (integralMatrixUnits p F n : Set (LinearPoints F n p)) :=
    Set.ext fun y => by
      rw [SetLike.mem_coe, mem_divisionRationalChartLevel_iff_linearLevel,
        linearLevel_eq_integralMatrixUnits]
      exact Iff.rfl
  rw [hset]
  exact isTwistedCosetCondition_comap (divisionRationalChartUnits D c) (fun _ => rfl)
    (isTwistedCosetCondition_integralMatrixUnits hγ)

/-- **Integral points of a local twisted norm fibre at almost all places.** Let `a ∈ Aˣ` be
unitary and regular. At all but finitely many finite places `q` of `ℚ`, any two points `y, y'` of
the good level of `G_ℚ(ℚ_q)` with `y θ_q(y) = y' θ_q(y') = 1 ⊗ a` satisfy `y' = l⁻¹ y θ_q(l)` for
some `l` in the good level. -/
theorem eventually_exists_divisionGoodLevels_twistedConj_eq
    {a : Aˣ} (ha : a ∈ D.involution.unitary)
    (hreg : JacquetLanglands.IsRegular F A a) :
    ∀ᶠ q : Global.FinitePlace ℚ in cofinite, ∀ y ∈ placeTwistedFibre D a (.inr q),
      ∀ y' ∈ placeTwistedFibre D a (.inr q), y ∈ divisionGoodLevels D (.inr q) →
        y' ∈ divisionGoodLevels D (.inr q) →
        ∃ l ∈ divisionGoodLevels D (.inr q),
          l⁻¹ * y * divisionRationalLocalTwist D (.inr q) l = y' := by
  set r := (reducedCharpoly F A (a : A)).resultant (derivative (reducedCharpoly F A (a : A)))
  have hr0 : r ≠ 0 := resultant_derivative_ne_zero (reducedCharpoly_monic F A _) hreg
  have hr := eventually_all_placesAbove (eventually_integralCoefficients r⁻¹)
  filter_upwards [eventually_isDivisionGoodPlace D,
    eventually_divisionRationalLocalPoint_mem_divisionGoodLevels D a, hr]
    with q hq hmem hrq y hy y' hy' hyK hy'K
  obtain ⟨p, _, rfl⟩ := exists_eq_rationalPrimePlace q
  set c := divisionGoodChart D hq
  set e := divisionRationalChartUnits D c
  set ρ := padicMatrixInvolution (p := p) D.toSecondKindInvolution c.charts
  set θ := divisionRationalLocalTwist D (.inr (rationalPrimePlace p))
  set x₀ := divisionRationalLocalPoint D (.inr (rationalPrimePlace p)) a
  rw [divisionGoodLevels_of_isDivisionGoodPlace D hq] at hmem hyK hy'K ⊢
  have hlev : ∀ z, z ∈ divisionRationalChartLevel D c ↔ e z ∈ integralMatrixUnits p F n :=
    fun z => by rw [mem_divisionRationalChartLevel_iff_linearLevel,
      linearLevel_eq_integralMatrixUnits]
  have hθ : ∀ z, e (θ z) = ρ.inverseUnits (e z) := fun z => by
    rw [divisionRationalChartUnits_localTwist, chartTwist_eq_inverseUnits]
  have hγ := isIntegralRegular_divisionRationalChartUnits_conj D c a 1
    (by rw [inv_one, one_mul, mul_one]; exact (mem_divisionRationalChartLevel_iff_linearLevel D c _).mp hmem)
    hr0 hrq
  rw [inv_one, one_mul, mul_one] at hγ
  have hu : e x₀ ∈ ρ.unitary := by
    have h := congrArg e (divisionRationalLocalTwist_localPoint D ha (.inr (rationalPrimePlace p)))
    rw [hθ] at h
    rw [AlgebraInvolution.unitary]
    exact h.symm
  have hN : ∀ z ∈ placeTwistedFibre D a (.inr (rationalPrimePlace p)),
      ρ.twistedNorm (e z) = e x₀ := fun z hz => by
    have hz' : z * θ z = x₀ := hz
    rw [AlgebraInvolution.twistedNorm, ← hθ, ← map_mul, hz']
  obtain ⟨l, hl, hl'⟩ := exists_integralMatrixUnits_twistedConj_eq D.toSecondKindInvolution c.charts
    (fun X hX => padicMatrixInvolution_mem_integralMatrixOrder D.toSecondKindInvolution c hX)
    (hasFixedPlaceUnitDifference_of_isUnramifiedAt hq.1) hu hγ ((hlev y).mp hyK)
    ((hlev y').mp hy'K) (hN y hy) (hN y' hy')
  refine ⟨e.symm l, (hlev _).mpr (by rw [MulEquiv.apply_symm_apply]; exact hl), ?_⟩
  apply e.injective
  rw [map_mul, map_mul, map_inv, hθ, MulEquiv.apply_symm_apply]
  exact hl'

/-- **Integral points of a local stable class of the unitary group at almost all places.** Let
`a ∈ Aˣ` be regular. At all but finitely many finite places `q` of `ℚ`, any two
points `y₁, y₂` of the good level of `G₀(ℚ_q)` whose images in `G_ℚ(ℚ_q)` are conjugate to
`1 ⊗ a` are conjugate by an element of the good level of `G₀(ℚ_q)`. -/
theorem eventually_exists_unitaryGoodLevels_conj_eq (a : Aˣ)
    (hreg : JacquetLanglands.IsRegular F A a) :
    ∀ᶠ q : Global.FinitePlace ℚ in cofinite, ∀ y₁ ∈ placeUnitaryStableSet D a (.inr q),
      ∀ y₂ ∈ placeUnitaryStableSet D a (.inr q), y₁ ∈ unitaryGoodLevels D (.inr q) →
        y₂ ∈ unitaryGoodLevels D (.inr q) →
        ∃ k ∈ unitaryGoodLevels D (.inr q), k⁻¹ * y₁ * k = y₂ := by
  set r := (reducedCharpoly F A (a : A)).resultant (derivative (reducedCharpoly F A (a : A)))
  have hr0 : r ≠ 0 := resultant_derivative_ne_zero (reducedCharpoly_monic F A _) hreg
  have hr := eventually_all_placesAbove (eventually_integralCoefficients r⁻¹)
  filter_upwards [eventually_isDivisionGoodPlace D, hr]
    with q hq hrq y₁ hy₁ y₂ hy₂ hy₁K hy₂K
  obtain ⟨g₁, hg₁⟩ := hy₁
  obtain ⟨g₂, hg₂⟩ := hy₂
  obtain ⟨p, _, rfl⟩ := exists_eq_rationalPrimePlace q
  set c := divisionGoodChart D hq
  set e := divisionRationalChartUnits D c
  set ρ := padicMatrixInvolution (p := p) D.toSecondKindInvolution c.charts
  set θ := divisionRationalLocalTwist D (.inr (rationalPrimePlace p))
  set inc := (G₀).affinePointsTarget (unitaryDivisionInclusion D)
    (placeCompletion ℚ (.inr (rationalPrimePlace p)))
  set x₀ := divisionRationalLocalPoint D (.inr (rationalPrimePlace p)) a
  rw [mem_unitaryGoodLevels, divisionGoodLevels_of_isDivisionGoodPlace D hq] at hy₁K hy₂K
  have hlev : ∀ z, z ∈ divisionRationalChartLevel D c ↔ e z ∈ integralMatrixUnits p F n :=
    fun z => by rw [mem_divisionRationalChartLevel_iff_linearLevel,
      linearLevel_eq_integralMatrixUnits]
  have hθ : ∀ z, e (θ z) = ρ.inverseUnits (e z) := fun z => by
    rw [divisionRationalChartUnits_localTwist, chartTwist_eq_inverseUnits]
  have hU : ∀ u, e (inc u) ∈ ρ.unitary := fun u => by
    have h := congrArg e (divisionRationalLocalTwist_unitaryDivisionInclusion D
      (.inr (rationalPrimePlace p)) u)
    rw [hθ] at h
    rw [AlgebraInvolution.unitary]
    exact h.symm
  have hγ := isIntegralRegular_divisionRationalChartUnits_conj D c a g₁
    (by rw [← hg₁]; exact (mem_divisionRationalChartLevel_iff_linearLevel D c _).mp hy₁K) hr0 hrq
  rw [← hg₁] at hγ
  have hx : (e (g₁⁻¹ * g₂))⁻¹ * e (inc y₁) * e (g₁⁻¹ * g₂) = e (inc y₂) := by
    rw [← map_inv, ← map_mul, ← map_mul, hg₁, hg₂]
    congr 1
    group
  obtain ⟨k', hk'u, hk'R, hk'⟩ := exists_unitary_integralMatrixUnits_conj_eq
    D.toSecondKindInvolution c.charts
    (fun X hX => padicMatrixInvolution_mem_integralMatrixOrder D.toSecondKindInvolution c hX)
    (hasFixedPlaceUnitDifference_of_isUnramifiedAt hq.1) (hU y₁) (hU y₂) hγ
    ((hlev _).mp hy₂K) hx
  have hfix : θ (e.symm k') = e.symm k' := by
    apply e.injective
    rw [hθ, MulEquiv.apply_symm_apply]
    have h : k' = ρ.units k'⁻¹ := hk'u
    exact h.symm
  obtain ⟨k, hk⟩ := exists_unitaryDivisionInclusion_eq_of_twist D _ (e.symm k') hfix
  have hinj : Function.Injective inc :=
    ((G₀).isClosedEmbedding_affinePointsTarget GQ
      (placeCompletion ℚ (.inr (rationalPrimePlace p)))
      (unitaryDivisionInclusion D)).isEmbedding.injective
  refine ⟨k, ?_, ?_⟩
  · rw [mem_unitaryGoodLevels, divisionGoodLevels_of_isDivisionGoodPlace D hq, hk, hlev,
      MulEquiv.apply_symm_apply]
    exact hk'R
  · apply hinj
    rw [map_mul, map_mul, map_inv, hk]
    apply e.injective
    rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
    exact hk'

/-- **The integral fibre conditions at a finite place.** At the finite place `q` of `ℚ`, for
`a ∈ Aˣ`:
* the point `1 ⊗ a` of `G_ℚ(ℚ_q)` lies in the good level `K_q` and every `x` with
  `x⁻¹ (1 ⊗ a) x ∈ K_q` is `c k` with `c` commuting with `1 ⊗ a` and `k ∈ K_q`;
* any two points `y, y' ∈ K_q` with `y θ_q(y) = y' θ_q(y') = 1 ⊗ a` satisfy `y' = l⁻¹ y θ_q(l)`
  for some `l ∈ K_q`;
* any two points `y₁, y₂` of the good level `K₀,q` of `G₀(ℚ_q)` whose images in `G_ℚ(ℚ_q)` are
  conjugate to `1 ⊗ a` satisfy `y₂ = k⁻¹ y₁ k` for some `k ∈ K₀,q`. -/
def IsPlaceIntegralFibre (a : Aˣ) (q : Global.FinitePlace ℚ) : Prop :=
  (divisionRationalLocalPoint D (.inr q) a ∈ divisionGoodLevels D (.inr q) ∧
    IsTwistedCosetCondition (MonoidHom.id _) (divisionRationalLocalPoint D (.inr q) a)
      (divisionGoodLevels D (.inr q) : Set (PlaceGroupPoints ℚ GQ (.inr q)))) ∧
  (∀ y ∈ placeTwistedFibre D a (.inr q), ∀ y' ∈ placeTwistedFibre D a (.inr q),
    y ∈ divisionGoodLevels D (.inr q) → y' ∈ divisionGoodLevels D (.inr q) →
    ∃ l ∈ divisionGoodLevels D (.inr q),
      l⁻¹ * y * divisionRationalLocalTwist D (.inr q) l = y') ∧
  (∀ y₁ ∈ placeUnitaryStableSet D a (.inr q), ∀ y₂ ∈ placeUnitaryStableSet D a (.inr q),
    y₁ ∈ unitaryGoodLevels D (.inr q) → y₂ ∈ unitaryGoodLevels D (.inr q) →
    ∃ k ∈ unitaryGoodLevels D (.inr q), k⁻¹ * y₁ * k = y₂)

/-- **The integral fibre conditions hold at almost all places** for `a ∈ Aˣ` unitary and
regular. -/
theorem eventually_isPlaceIntegralFibre {a : Aˣ} (ha : a ∈ D.involution.unitary)
    (hreg : JacquetLanglands.IsRegular F A a) :
    ∀ᶠ q : Global.FinitePlace ℚ in cofinite, IsPlaceIntegralFibre D a q := by
  filter_upwards [eventually_isTwistedCosetCondition_id_divisionGoodLevels D a hreg,
    eventually_exists_divisionGoodLevels_twistedConj_eq D ha hreg,
    eventually_exists_unitaryGoodLevels_conj_eq D a hreg] with q h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

/-- For `a ∈ Aˣ` unitary and regular there is a finite set `S` of places of `ℚ` such that the
integral fibre conditions hold at every finite place `q` with `q ∉ S`. -/
theorem exists_finset_isPlaceIntegralFibre {a : Aˣ} (ha : a ∈ D.involution.unitary)
    (hreg : JacquetLanglands.IsRegular F A a) :
    ∃ S : Finset (Place ℚ), ∀ q : Global.FinitePlace ℚ, (.inr q : Place ℚ) ∉ S →
      IsPlaceIntegralFibre D a q := by
  have hfin := Filter.eventually_cofinite.mp (eventually_isPlaceIntegralFibre D ha hreg)
  refine ⟨(hfin.image (Sum.inr : Global.FinitePlace ℚ → Place ℚ)).toFinset, fun q hq => ?_⟩
  by_contra h
  exact hq (by
    rw [Set.Finite.mem_toFinset]
    exact ⟨q, h, rfl⟩)

end PlaceIntegral

end Langlands.Shimura.HarrisClozel
