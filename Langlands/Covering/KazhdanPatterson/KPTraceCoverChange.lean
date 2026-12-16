import Langlands.Covering.KazhdanPatterson.KPTracePowerCoordinate
import Langlands.Covering.KazhdanPatterson.KPTraceAdaptedUnit

/-! # Central averages and level units under an automorphism of a cover -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory GeneralLinear
open NormalizedTwoCocycle.Extension (projection inl range_inl_eq_ker_projection projection_inl)
open Subgroup (center)
attribute [local instance] trivialCoefficientAction
set_option quotPrecheck false

section General
variable {G A : Type*} [Group G] [CommGroup A] {σ : CentralTwoCocycle G A}
local notation "E" => σ.Extension

/-- An automorphism over the identity fixing the coefficient subgroup pointwise. -/
def kpTraceCoverChange (σ : CentralTwoCocycle G A) (a : σ.Extension ≃* σ.Extension) : Prop :=
  (∀ x, projection σ (a x) = projection σ x) ∧ (∀ b, a (inl σ b) = inl σ b)

namespace kpTraceCoverChange
variable {a : σ.Extension ≃* σ.Extension} (ha : kpTraceCoverChange σ a)
  {ε : A →* ℂˣ} {u : σ.Extension → ℂ}
include ha

theorem symm : kpTraceCoverChange σ a.symm := by
  constructor
  · intro x
    exact (ha.1 (a.symm x)).symm.trans (congrArg (projection σ) (a.apply_symm_apply x))
  · intro b
    exact a.symm_apply_eq.mpr (ha.2 b).symm

theorem level {L : Subgroup E} (hu : kpTraceLevelUnit L (inl σ) ε u) :
    kpTraceLevelUnit (L.map a.toMonoidHom) (inl σ) ε (u ∘ a.symm) := by
  refine ⟨?_,?_,?_⟩
  · intro b y
    rw [Function.comp_apply, map_mul, ha.symm.2, hu.1]
    rfl
  · rintro _ ⟨k,hk,rfl⟩
    rw [Function.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    exact hu.2.1 k hk
  · intro y hy
    obtain ⟨b,k,hk,he⟩ := hu.2.2 (a.symm y) hy
    refine ⟨b,a k,⟨k,hk,rfl⟩,?_⟩
    rw [a.symm_apply_eq.mp he, map_mul, ha.2]

/-- Anti-genuineness cancels the change in the central character pointwise,
so the central measure is arbitrary. -/
theorem average [MeasurableSpace (center E)] (p : Measure (center E))
    (η : center E →* ℂˣ) (hη : ∀ b, η ⟨inl σ b,σ.inl_mem_center b⟩ = ε b)
    (hu : ∀ b y, u (inl σ b * y) = (ε⁻¹ b : ℂ) * u y) :
    centerAverage p η (u ∘ a.symm) ∘ a = centerAverage p (η.comp (Subgroup.centerCongr a).toMonoidHom) u := by
  funext x
  apply integral_congr_ae
  filter_upwards with z
  have hz : z.val * (a z.val)⁻¹ ∈ (inl σ).range := by
    rw [range_inl_eq_ker_projection, MonoidHom.mem_ker, map_mul, map_inv, ha.1, mul_inv_cancel]
  obtain ⟨b,hb⟩ := hz
  have he : z.val = inl σ b * a z.val := (eq_mul_inv_iff_mul_eq.mp hb).symm
  have hg : a.symm z.val = inl σ b * z.val := a.symm_apply_eq.mpr (by rw [map_mul,ha.2]; exact he)
  have he' : η z = ε b * η (Subgroup.centerCongr a z) := by
    have hez : z = ⟨inl σ b, σ.inl_mem_center b⟩ * Subgroup.centerCongr a z := Subtype.ext he
    exact (congrArg η hez).trans ((map_mul η _ _).trans (congrArg (· * _) (hη b)))
  change u (a.symm (z.val * a x)) * (η z : ℂ) = u (z.val * x) * (η (Subgroup.centerCongr a z) : ℂ)
  rw [map_mul, a.symm_apply_apply, hg, mul_assoc, hu, he', Units.val_mul, MonoidHom.inv_apply]
  rw [mul_mul_mul_comm, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

end kpTraceCoverChange
end General

section Transport
variable {F : Type} [Field F] {r n : ℕ} {A : Type} [CommGroup A]
  {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {τ : CentralTwoCocycle (GeneralLinear r F) A}
  (J : σ.Extension ≃* τ.Extension) (hJ : ∀ x, projection σ (J.symm x) = projection τ x)
  {e : σ.Extension ≃* σ.Extension}

include hJ in
theorem PreservesPowerCoordinates.transport (he : PreservesPowerCoordinates σ e) :
    kpTraceCoverChange τ (J.symm.trans (e.trans J)) := by
  have hp (y : σ.Extension) : projection τ (J y) = projection σ y := by
    rw [← hJ, J.symm_apply_apply]
  constructor
  · intro x
    rw [MulEquiv.trans_apply, MulEquiv.trans_apply, hp, he.1, hJ]
  · intro b
    have hb := he.over_pow (((hJ (inl τ b)).trans (projection_inl τ b)).trans (one_pow n).symm)
    rw [MulEquiv.trans_apply, MulEquiv.trans_apply, hb, J.apply_symm_apply]
end Transport
end Langlands.KazhdanPatterson
