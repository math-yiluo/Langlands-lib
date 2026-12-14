import Langlands.Shimura.PEL.HarrisKottwitzVirtualWittUnramified

/-! # A common normalizing scalar for the virtual frame -/

noncomputable section

open Langlands.DieudonneModule
namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualWitt

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    {J : Type} [Field J] [Algebra ℚ_[p] J] {r : ℕ} {f : J ≃ₐ[ℚ_[p]] J}
    (i : PeriodicEmbedding p k f r) (j : J →ₐ[ℚ_[p]] PadicAlgCl p)
local notation "W" => WittVector p k
local notation "QW" => FractionRing (WittVector p k)
local notation "σ" => WittVector.FractionRing.frobenius p k
local notation "ν" => (PadicAlgCl.valued p).v

/-- The embedding in rational Witt vectors carries integers to integers. -/
theorem PeriodicEmbedding.integral (x : J) (hx : ‖j x‖ ≤ 1) :
    ∃ a : W, algebraMap W QW a = i.embedding x := by
  have hI : IsIntegral (LocalGalois.baseIntegers ℚ_[p]) (j x) :=
    (LocalGalois.integral_iff_mem_spectralIntegers ℚ_[p] (PadicAlgCl p) (j x)).mpr hx
  have hJ := (isIntegral_algHom_iff (j.restrictScalars (LocalGalois.baseIntegers ℚ_[p]))
    j.injective).mp hI
  let φ : LocalGalois.baseIntegers ℚ_[p] →+* ℤ_[p] :=
    { toFun := fun a => ⟨(a : ℚ_[p]), by
        have ha := a.2
        rw [Valuation.mem_valuationSubring_iff] at ha
        exact_mod_cast ha⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  apply IsIntegrallyClosed.isIntegral_iff.mp
  apply IsIntegral.map_of_comp_eq ((padicToWitt p k).comp φ) i.embedding _ hJ
  symm
  apply RingHom.ext
  intro a
  exact (i.scalars (algebraMap ℤ_[p] ℚ_[p] (φ a))).trans (padicToWittFraction_algebraMap p k _)

theorem PeriodicEmbedding.unit (x : J) (hx : ‖j x‖ = 1) :
    ∃ a : W, IsUnit a ∧ algebraMap W QW a = i.embedding x := by
  have hn : x ≠ 0 := by intro h; simp [h] at hx
  obtain ⟨a, ha⟩ := i.integral j x hx.le
  obtain ⟨b, hb⟩ := i.integral j x⁻¹ (by rw [map_inv₀, norm_inv, hx, inv_one])
  refine ⟨a, IsUnit.of_mul_eq_one b ?_, ha⟩
  apply IsFractionRing.injective W QW
  rw [map_mul, ha, hb, ← map_mul, mul_inv_cancel₀ hn, map_one, map_one]

variable [IsAlgClosed k]

/-- The normalizing equation converts the factor of the prime in the dual
Frobenius into the prescribed similitude multiplier. -/
def Normalizes (m : J) (d : QWˣ) : Prop :=
  σ d.val * i.embedding m = (p : QW) * d.val

theorem PeriodicEmbedding.exists_normalizer (m : J) (hm : ν (j m) = ν p) :
    ∃ d : QWˣ, Normalizes i m d := by
  have hn : ‖j m‖ = ‖(p : PadicAlgCl p)‖ := congrArg (fun z : NNReal => (z : ℝ)) hm
  have hp : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨a, ha, he⟩ := i.unit j (m / p) (by
    rw [map_div₀, map_natCast, norm_div, hn, div_self (norm_ne_zero_iff.mpr hp)])
  have ha₀ : a.coeff 0 ≠ 0 := (ha.map (WittVector.constantCoeff : W →+* k)).ne_zero
  have h₁ : (1 : W).coeff 0 ≠ 0 := (isUnit_one.map (WittVector.constantCoeff : W →+* k)).ne_zero
  let b := WittVector.frobeniusRotation p ha₀ h₁
  have hb : b ≠ 0 := WittVector.frobeniusRotation_nonzero p ha₀ h₁
  refine ⟨Units.mk0 (algebraMap W QW b) ((map_ne_zero_iff _ (IsFractionRing.injective W QW)).mpr hb), ?_⟩
  change σ (algebraMap W QW b) * i.embedding m = (p : QW) * algebraMap W QW b
  have h : WittVector.frobeniusEquiv p k b * a = b * 1 :=
    WittVector.frobenius_frobeniusRotation p ha₀ h₁
  have h' := congrArg (algebraMap W QW) h
  rw [map_mul, ← IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := QW) (L := QW), he,
    map_div₀, map_natCast, mul_one, ← mul_div_assoc,
    div_eq_iff (WittVector.FractionRing.p_nonzero p k), mul_comm _ (p : QW)] at h'
  exact h'

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualWitt
