import Langlands.TraceFormula.UnitarySubalgebraCoset
import Langlands.TraceFormula.IntegralCentralizerCoset
import Langlands.Shimura.Unitary.PadicMatrixInvolution
import Langlands.Shimura.Unitary.KottwitzSplitChartDescent
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.SetTheory.Ordinal.Basic

/-!
# The integral coset condition for the unitary group in `p`-adic matrix charts

Let `M = ∏_{w | p} M_n(K_w)` be the product of the matrix charts at the places of `K` above a
rational prime `p`, with the transported involution `ρ` and its unitary group `U = {g | g ρ(g) = 1}`.
For `γ ∈ U` whose component at every place lies in `GL_n(O_w)` with characteristic polynomial
separable over `O_w`, every `x ∈ U` with `x⁻¹ γ x` integral is `c k` with `c ∈ U_γ` and `k`
integral, provided `ρ` preserves the integral order and every conjugation-fixed place carries an
integral `a` with `a - ā` a unit. See `PadicUnitaryIntegralCoset.md`.
-/

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField TensorProduct

namespace Langlands.Shimura.KottwitzUnramified.PadicCharts

open Langlands.Global.AdelicFunctoriality Langlands.TraceFormula Langlands.GeneralLinearGroup

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [NumberField K] {n : ℕ}

local notation "v" => rationalPrimePlace p
local notation "M" => MatrixProduct K v n
local notation "Lw" w => adicCompletion K (Subtype.val w)
local notation "Ow" w => adicCompletionIntegers K (Subtype.val w)
local notation "Mw" w => Matrix (Fin n) (Fin n) (Lw w)

section Integral

/-- The valuation ring of a completion, as a subring, is local. -/
scoped instance completedIntegersSubringLocal (w : FinitePlacesAbove K v) :
    IsLocalRing (Ow w).toSubring :=
  inferInstanceAs (IsLocalRing (Ow w))

variable (p K n) in
/-- The integral units of the matrix product: units `g` with `g` and `g⁻¹` integral at every
place above `p`. -/
def integralMatrixUnits : Subgroup Mˣ :=
  subalgebraUnits (integralMatrixOrder p K n)

theorem mem_integralMatrixUnits (g : Mˣ) :
    g ∈ integralMatrixUnits p K n ↔
      (∀ w i j, (g : M) w i j ∈ Ow w) ∧ (∀ w i j, ((g⁻¹ : Mˣ) : M) w i j ∈ Ow w) := by
  rw [integralMatrixUnits, mem_subalgebraUnits, mem_integralMatrixOrder, mem_integralMatrixOrder]

/-- A unit of the matrix product whose component at every place lies in `GL_n(O_w)` and has
characteristic polynomial separable over `O_w`. -/
def IsIntegralRegular (g : Mˣ) : Prop :=
  ∀ w : FinitePlacesAbove K v,
    ∃ h : (∀ i j, (g : M) w i j ∈ (Ow w).toSubring) ∧
        (∀ i j, ((g⁻¹ : Mˣ) : M) w i j ∈ (Ow w).toSubring),
      (integralMatrixOf (Ow w).toSubring ((g : M) w) h.1).charpoly.Separable

/-- Conjugates into the integral units of an integral regular `g` lie in `Z(g)` times the
integral units. -/
theorem isTwistedCosetCondition_integralMatrixUnits {g : Mˣ} (hg : IsIntegralRegular g) :
    IsTwistedCosetCondition (MonoidHom.id Mˣ) g (integralMatrixUnits p K n : Set Mˣ) := by
  intro x hx
  rw [MonoidHom.id_apply, SetLike.mem_coe, mem_integralMatrixUnits] at hx
  have hloc (w : FinitePlacesAbove K v) :
      ∃ c ∈ twistedCentralizer (MonoidHom.id (Matrix.GeneralLinearGroup (Fin n) (Lw w)))
          (MulEquiv.piUnits g w),
        ∃ k ∈ integralSubgroup (Fin n) (Ow w).toSubring, MulEquiv.piUnits x w = c * k := by
    obtain ⟨h1, h2⟩ := hg w
    refine isTwistedCosetCondition_integral (γ := MulEquiv.piUnits g w) _
      ((mem_integralSubgroup _ _ _).2 h1) h2
      (MulEquiv.piUnits x w) ?_
    rw [MonoidHom.id_apply, SetLike.mem_coe, mem_integralSubgroup]
    exact ⟨fun i j => hx.1 w i j, fun i j => hx.2 w i j⟩
  choose c hc k hk hck using hloc
  refine ⟨MulEquiv.piUnits.symm c, ?_, MulEquiv.piUnits.symm k, ?_, ?_⟩
  · rw [mem_twistedCentralizer, MonoidHom.id_apply]
    apply MulEquiv.piUnits.injective
    funext w
    have h := hc w
    rw [mem_twistedCentralizer, MonoidHom.id_apply] at h
    simpa only [map_mul, map_inv, MulEquiv.apply_symm_apply, Pi.mul_apply, Pi.inv_apply] using h
  · rw [SetLike.mem_coe, mem_integralMatrixUnits]
    exact ⟨fun w i j => ((mem_integralSubgroup _ _ _).1 (hk w)).1 i j,
      fun w i j => ((mem_integralSubgroup _ _ _).1 (hk w)).2 i j⟩
  · apply MulEquiv.piUnits.injective
    funext w
    simpa only [map_mul, MulEquiv.apply_symm_apply, Pi.mul_apply] using hck w

/-- Elements commuting with an integral regular `g` commute with each other. -/
theorem commute_of_isIntegralRegular {g : Mˣ} (hg : IsIntegralRegular g) {x y : M}
    (hx : Commute (g : M) x) (hy : Commute (g : M) y) : Commute x y := by
  change x * y = y * x
  funext w
  obtain ⟨h1, h2⟩ := hg w
  have hs : ((g : M) w).charpoly.Separable := by
    have h := h2.map (f := (Ow w).toSubring.subtype)
    rwa [← Matrix.charpoly_map, integralMatrixOf_map] at h
  exact (KottwitzLocal.commute_of_separable_charpoly hs
    (show Commute ((g : M) w) (x w) from congrFun hx w)
    (show Commute ((g : M) w) (y w) from congrFun hy w)).eq

end Integral

section Unitary

variable {E A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  (σ : SecondKindInvolution E K A)
  (φ : PlaceCharts K A (rationalPrimePlace p) n)

local notation "bar" => placeConj (E := E) v
local notation "ρ" => padicMatrixInvolution σ φ

/-- The transported involution on a family of scalars conjugates the scalar at the conjugate
place. -/
theorem padicMatrixInvolution_scalars (t : ∀ w : FinitePlacesAbove K v, Lw w)
    (w : FinitePlacesAbove K v) :
    ρ (fun q => algebraMap (Lw q) (Mw q) (t q)) w =
      algebraMap (Lw w) (Mw w) (completedConj (E := E) w (t (bar w))) := by
  rw [padicMatrixInvolution_apply_place, AlgEquiv.commutes]
  change φ w (tensorConj σ w (t (bar w) ⊗ₜ[K] (1 : A))) = _
  rw [tensorConj_tmul, σ.involution.apply_one]
  exact (φ w).commutes _

omit [NumberField E] in
/-- A central integral element `τ` with `τ - ρ(τ)` an integral unit exists as soon as every
conjugation-fixed place carries an integral `a` with `a - ā` a unit of `O_w`. -/
theorem exists_scalar_sub_involution_unit
    (hfixed : ∀ (w : FinitePlacesAbove K v) (hw : bar w = w),
      ∃ a ∈ Ow w, ∃ b ∈ Ow w, (a - completedConjTo w w hw a) * b = 1) :
    ∃ t : ∀ w : FinitePlacesAbove K v, Lw w, (∀ w, t w ∈ Ow w) ∧
      ∃ s : ∀ w : FinitePlacesAbove K v, Lw w, (∀ w, s w ∈ Ow w) ∧
        ∀ w, (t w - completedConj (E := E) w (t (bar w))) * s w = 1 := by
  classical
  choose a ha b hb hab using hfixed
  let t : ∀ w : FinitePlacesAbove K v, Lw w := fun w =>
    if hw : bar w = w then a w hw else if WellOrderingRel w (bar w) then 1 else 0
  have ht : ∀ w, t w ∈ Ow w := by
    intro w
    by_cases hw : bar w = w
    · simp only [t, hw, ↓reduceDIte]
      exact ha w hw
    · simp only [t, hw, ↓reduceDIte]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
  have hs : ∀ w, ∃ s ∈ Ow w, (t w - completedConj (E := E) w (t (bar w))) * s = 1 := by
    intro w
    by_cases hw : bar w = w
    · refine ⟨b w hw, hb w hw, ?_⟩
      rw [← completedConjTo_apply_family w w hw t]
      simp only [t, hw, ↓reduceDIte]
      exact hab w hw
    · have hw' : ¬ w = bar w := fun h => hw h.symm
      have htw : t w = if WellOrderingRel w (bar w) then 1 else 0 := by
        simp only [t, hw, ↓reduceDIte]
      have htb : t (bar w) = if WellOrderingRel (bar w) w then 1 else 0 := by
        simp only [t, placeConj_placeConj, hw', ↓reduceDIte]
      rw [htw, htb]
      by_cases hr : WellOrderingRel w (bar w)
      · have hr' : ¬ WellOrderingRel (bar w) w := asymm hr
        simp only [hr, hr', ↓reduceIte, map_zero, sub_zero, one_mul]
        exact ⟨1, one_mem _, rfl⟩
      · have hr' : WellOrderingRel (bar w) w := by
          rcases trichotomous_of WellOrderingRel w (bar w) with h | h | h
          · exact absurd h hr
          · exact absurd h.symm hw
          · exact h
        simp only [hr, hr', ↓reduceIte, map_one, zero_sub]
        exact ⟨-1, neg_mem (one_mem _), by rw [neg_mul_neg, one_mul]⟩
  choose s hsO hst using hs
  exact ⟨t, ht, s, hsO, hst⟩

/-- **The integral coset condition on the `p`-adic unitary group.** Suppose the transported
involution `ρ` preserves the integral order and every conjugation-fixed place carries an
integral `a` with `a - ā` a unit. Then for `γ ∈ U` integral regular at every place, every
`x ∈ U` with `x⁻¹ γ x` an integral unit is `c k` with `c ∈ U_γ` and `k ∈ U` an integral unit. -/
theorem isTwistedCosetCondition_padicUnitary_integral
    (hstable : ∀ X ∈ integralMatrixOrder p K n, ρ X ∈ integralMatrixOrder p K n)
    (hfixed : ∀ (w : FinitePlacesAbove K v) (hw : bar w = w),
      ∃ a ∈ Ow w, ∃ b ∈ Ow w, (a - completedConjTo w w hw a) * b = 1)
    {γ : (ρ).unitary} (hγ : IsIntegralRegular (γ : Mˣ)) :
    IsTwistedCosetCondition (MonoidHom.id (ρ).unitary) γ
      (((integralMatrixUnits p K n).comap (ρ).unitary.subtype : Subgroup (ρ).unitary) :
        Set (ρ).unitary) := by
  have : Finite (IsLocalRing.ResidueField ℤ_[p]) := Finite.of_equiv _ (PadicInt.residueField (p := p)).symm.toEquiv
  have : Module.Finite ℤ_[p] (integralMatrixOrder p K n) :=
    Module.Finite.iff_fg.mpr (integralMatrixOrder_fg p K n)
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
  have hτ : τ ∈ subalgebraCentralizer (integralMatrixOrder p K n) (((γ : Mˣ) : M)) := by
    rw [mem_subalgebraCentralizer]
    refine ⟨hscalar t ht, ?_⟩
    funext w
    exact (Algebra.commutes (t w) (((γ : Mˣ) : M) w)).symm
  refine isTwistedCosetCondition_unitary_subalgebraUnits (O := ℤ_[p])
    (isTwistedCosetCondition_integralMatrixUnits hγ)
    (fun x _ y _ hx hy => commute_of_isIntegralRegular hγ hx hy) hstable (RingEquiv.refl ℤ_[p])
    (fun a => ?_) hτ (hscalar s hsO) ?_ ?_
  · rw [RingEquiv.refl_apply, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] M,
      AlgebraInvolution.apply_algebraMap]
  · rw [hρτ]
    funext w
    simp only [τ, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, ← map_sub, ← map_mul, hst w,
      map_one]
  · rw [hρτ]
    funext w
    simp only [τ, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, ← map_sub, ← map_mul]
    rw [mul_comm, hst w, map_one]

end Unitary

end Langlands.Shimura.KottwitzUnramified.PadicCharts
