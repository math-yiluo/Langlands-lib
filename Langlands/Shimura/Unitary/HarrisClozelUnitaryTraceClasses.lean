import Langlands.Shimura.Unitary.HarrisClozelCompactTraceFormulas
import Langlands.Shimura.Unitary.HarrisClozelUnitaryAdelicCoordinates

/-! # The classes of the unitary trace formula in unitary coordinates

For the rational unitary group `G₀` of a division datum, the principal norm-one points are
identified with the unitary units of `A` and the norm-one adelic points with the unitary units of
`𝔸_E ⊗_E A`. In these coordinates, conjugacy of principal points under the principal subgroup is
unitary conjugacy in `A`, and the contribution condition of the trace formula becomes a
condition on adelic units that is invariant under adelic unitary conjugation. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false

open CategoryTheory AlgebraicGeometry NumberField
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula Langlands.GroupScheme
open Langlands.Shimura.AlgebraInvolution
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra F A] [Algebra E A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "G₀" => D.rationalUnitaryGroupScheme
local notation "H₀" => AdelicGroupPoints ℚ G₀
local notation "N₀" => normOneSubgroup ℚ G₀
local notation "Γ₀" => rationalNormOneSubgroup ℚ G₀

private theorem baseChangeUnit_adeles_injective :
    Function.Injective (baseChangeUnit (k := E) (Adeles E) : Aˣ →* (Adeles E ⊗[E] A)ˣ) :=
  Units.map_injective
    (Algebra.TensorProduct.includeRight_injective (AdeleRing.algebraMap_injective (𝓞 E) E))

/-- The rational points of the unitary group inject into its norm-one adelic points. -/
theorem rationalNormOne_injective : Function.Injective (rationalNormOne ℚ G₀) := by
  intro q q' h
  have h' := congrArg (fun x : N₀ => ((unitaryAdelicEquiv D (x : H₀)).val : (Adeles E ⊗[E] A)ˣ)) h
  simp only [rationalNormOne_val, unitaryAdelicEquiv_rational] at h'
  exact (unitaryRationalEquiv D).injective (Subtype.ext (baseChangeUnit_adeles_injective h'))

/-- **Coordinates on the principal norm-one points.** The principal subgroup of the norm-one
adelic points of `G₀` is identified with the unitary units of `A`. -/
def rationalNormOneEquiv : Γ₀ ≃* D.involution.unitary :=
  (MonoidHom.ofInjective (rationalNormOne_injective D)).symm.trans
    (unitaryRationalEquiv D)

variable (hdiv : D.IsDivision) (hG₀ : D.rationalUnitaryGroupScheme.IsConnectedReductive)

/-- **Coordinates on the norm-one points.** For the division datum the norm-one adelic points
of `G₀` are all adelic points, identified with the unitary units of `𝔸_E ⊗_E A`. -/
def unitaryNormOneEquiv : N₀ ≃* (D.involution.baseChange (Adeles E)).unitary :=
  ((MulEquiv.subgroupCongr (rationalUnitaryNormOneSubgroup_eq_top D hdiv hG₀)).trans
    Subgroup.topEquiv).trans (unitaryAdelicEquiv D)

theorem unitaryNormOneEquiv_apply (x : N₀) :
    unitaryNormOneEquiv D hdiv hG₀ x = unitaryAdelicEquiv D (x : H₀) := rfl

/-- The coordinates of a principal norm-one point `p` are `1 ⊗ g` for the rational
coordinates `g` of `p`. -/
theorem unitaryNormOneEquiv_rational (p : Γ₀) :
    ((unitaryNormOneEquiv D hdiv hG₀ (p : N₀)).val : (Adeles E ⊗[E] A)ˣ) =
      baseChangeUnit (Adeles E) ((rationalNormOneEquiv D p).val : Aˣ) := by
  obtain ⟨q, hq⟩ := p.property
  have hp : rationalNormOneEquiv D p = unitaryRationalEquiv D q := by
    change unitaryRationalEquiv D ((MonoidHom.ofInjective (rationalNormOne_injective D)).symm p) = _
    congr 1
    exact (MulEquiv.symm_apply_eq _).mpr (Subtype.ext hq.symm)
  rw [hp, unitaryNormOneEquiv_apply, ← hq, rationalNormOne_val]
  exact unitaryAdelicEquiv_rational D q

/-- **Conjugacy of principal points.** Two principal norm-one points are conjugate under the
principal subgroup exactly when their coordinates are conjugate under the unitary group
of `A`. -/
theorem isTwistedConjugate_rationalNormOne_iff (p p' : Γ₀) :
    IsTwistedConjugate Γ₀ (MonoidHom.id N₀) (p : N₀) (p' : N₀) ↔
      IsTwistedConjugate D.involution.unitary (MonoidHom.id Aˣ)
        ((rationalNormOneEquiv D p).val : Aˣ) ((rationalNormOneEquiv D p').val : Aˣ) := by
  constructor
  · rintro ⟨h, hh, hconj⟩
    refine ⟨(rationalNormOneEquiv D ⟨h, hh⟩).val, (rationalNormOneEquiv D ⟨h, hh⟩).property, ?_⟩
    have hc : (⟨h, hh⟩ : Γ₀)⁻¹ * p * ⟨h, hh⟩ = p' := Subtype.ext hconj
    rw [← hc]
    simp only [_root_.map_mul, _root_.map_inv, Subgroup.coe_mul, Subgroup.coe_inv,
      MonoidHom.id_apply]
  · rintro ⟨u, hu, hconj⟩
    refine ⟨((rationalNormOneEquiv D).symm ⟨u, hu⟩ : N₀), ((rationalNormOneEquiv D).symm ⟨u, hu⟩).property, ?_⟩
    have hc : ((rationalNormOneEquiv D).symm ⟨u, hu⟩)⁻¹ * p * (rationalNormOneEquiv D).symm ⟨u, hu⟩ = p' := by
      apply (rationalNormOneEquiv D).injective
      apply Subtype.ext
      simp only [_root_.map_mul, _root_.map_inv, MulEquiv.apply_symm_apply, Subgroup.coe_mul,
        Subgroup.coe_inv]
      exact hconj
    exact congrArg Subtype.val hc

/-- An adelic unit `u` is contributing for a function `f` on the norm-one points when some
conjugate `v⁻¹ u v` by an adelic unitary unit is unitary and `f` does not vanish at the
corresponding norm-one point. -/
def IsUnitaryContributing (f : N₀ → ℂ) (u : (Adeles E ⊗[E] A)ˣ) : Prop :=
  ∃ (v : (D.involution.baseChange (Adeles E)).unitary) (hu : (v : (Adeles E ⊗[E] A)ˣ)⁻¹ * u * v ∈ (D.involution.baseChange (Adeles E)).unitary),
    f ((unitaryNormOneEquiv D hdiv hG₀).symm ⟨_, hu⟩) ≠ 0

/-- Contribution is invariant under conjugation by adelic unitary units. -/
theorem IsUnitaryContributing.of_isTwistedConjugate (f : N₀ → ℂ) {u u' : (Adeles E ⊗[E] A)ˣ}
    (h : IsTwistedConjugate (D.involution.baseChange (Adeles E)).unitary (MonoidHom.id (Adeles E ⊗[E] A)ˣ) u u')
    (hu : IsUnitaryContributing D hdiv hG₀ f u) : IsUnitaryContributing D hdiv hG₀ f u' := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨v, hv, hf⟩ := hu
  have he : ((⟨c, hc⟩⁻¹ * v : (D.involution.baseChange (Adeles E)).unitary) : (Adeles E ⊗[E] A)ˣ)⁻¹ *
      (c⁻¹ * u * (MonoidHom.id (Adeles E ⊗[E] A)ˣ) c) * (⟨c, hc⟩⁻¹ * v : (D.involution.baseChange (Adeles E)).unitary) =
      (v : (Adeles E ⊗[E] A)ˣ)⁻¹ * u * v := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, MonoidHom.id_apply, mul_inv_rev, inv_inv,
      mul_assoc, mul_inv_cancel_left]
  refine ⟨⟨c, hc⟩⁻¹ * v, he ▸ hv, ?_⟩
  convert hf using 3
  exact Subtype.ext he

/-- **Contribution in coordinates.** A principal norm-one point `p` contributes to the trace
formula for `f` exactly when the scalar extension `1 ⊗ g` of its coordinates is
contributing. -/
theorem exists_ne_zero_iff_isUnitaryContributing (f : N₀ → ℂ) (p : Γ₀) :
    (∃ x : N₀, f (twistedConj (MonoidHom.id N₀) x (p : N₀)) ≠ 0) ↔
      IsUnitaryContributing D hdiv hG₀ f
        (baseChangeUnit (Adeles E) ((rationalNormOneEquiv D p).val : Aˣ)) := by
  let φ := unitaryNormOneEquiv D hdiv hG₀
  have key : ∀ x : N₀, ((φ (x⁻¹ * p * x)).val : (Adeles E ⊗[E] A)ˣ) =
      ((φ x : (D.involution.baseChange (Adeles E)).unitary) : (Adeles E ⊗[E] A)ˣ)⁻¹ *
        baseChangeUnit (Adeles E) ((rationalNormOneEquiv D p).val : Aˣ) *
          ((φ x : (D.involution.baseChange (Adeles E)).unitary) : (Adeles E ⊗[E] A)ˣ) := by
    intro x
    rw [← unitaryNormOneEquiv_rational D hdiv hG₀ p]
    simp only [φ, _root_.map_mul, _root_.map_inv, Subgroup.coe_mul, Subgroup.coe_inv]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨φ x, key x ▸ (φ (x⁻¹ * p * x)).property, ?_⟩
    have hs : (⟨_, key x ▸ (φ (x⁻¹ * p * x)).property⟩ : (D.involution.baseChange (Adeles E)).unitary) = φ (x⁻¹ * p * x) :=
      Subtype.ext (key x).symm
    rw [hs, MulEquiv.symm_apply_apply]
    exact hx
  · rintro ⟨v, hv, hf⟩
    refine ⟨φ.symm v, ?_⟩
    have hs : (⟨_, hv⟩ : (D.involution.baseChange (Adeles E)).unitary) = φ ((φ.symm v)⁻¹ * p * φ.symm v) := by
      apply Subtype.ext
      rw [key, MulEquiv.apply_symm_apply]
    rw [hs, MulEquiv.symm_apply_apply] at hf
    exact hf

end Langlands.Shimura.HarrisClozel
