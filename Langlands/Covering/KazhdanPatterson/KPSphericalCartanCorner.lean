import Langlands.Covering.KazhdanPatterson.KPSphericalCartanSum
import Langlands.Covering.KazhdanPatterson.KPTameSphericalCharacter
import Langlands.Covering.KazhdanPatterson.SphericalCosetCompression

/-! # Compact Hecke operators in a spherical model -/

noncomputable section

namespace Langlands.KazhdanPatterson.CoverSphericalModel

open GeneralLinear GeneralLinear.Iwasawa Conductor Multiplicative BaseChange Hecke MeasureTheory
open Hecke.HeckeAlgebra.Corner (doubleCoset)

variable {F Γ₀ G C : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] [Group G] [Group C]
  {v : Valuation F Γ₀} {m : ℕ} (M : CoverSphericalModel v m G C)
  (b : SphericalDominantExponents m) [TopologicalSpace G] [IsTopologicalGroup G]
  (I : OpenSubgroup G) (hi : M.κ.range = I.toSubgroup)

local notation "K" => integralSubgroup v.integer m
local notation "t" => M.t (ofAdd b.val)
local notation "Q" => I ⧸ conjIntersectionSubgroup I (t)
local notation "A" => K ⧸ M.cartanStabilizer b

/-- The integral lift into the chosen open subgroup. -/
def integralInto (hi : M.κ.range = I.toSubgroup) (k : K) : I := ⟨M.κ k, show M.κ k ∈ I.toSubgroup from hi ▸
  (show M.κ k ∈ M.κ.range from ⟨k, rfl⟩)⟩

omit [IsTopologicalGroup G] in
theorem integralInto_mk_eq_iff (k l : K) :
    (QuotientGroup.mk (M.integralInto I hi k) : Q) = QuotientGroup.mk (M.integralInto I hi l) ↔
    (QuotientGroup.mk k : A) = QuotientGroup.mk l := by
  rw [QuotientGroup.eq, mem_conjIntersectionSubgroup]
  change (t)⁻¹ * ((M.κ k)⁻¹ * M.κ l) * t ∈ I.toSubgroup ↔ _
  rw [← hi, ← map_inv M.κ k, ← map_mul]
  constructor
  · intro h
    apply (M.cartan_mk_eq_iff b k l).mp
    rw [QuotientGroup.eq, mul_inv_rev, mul_assoc, ← mul_assoc (M.κ k)⁻¹, ← map_inv M.κ k,
      ← map_mul, ← mul_assoc]
    exact (le_sup_left : M.κ.range ≤ M.κ.range ⊔ M.ζ.range) h
  · intro h
    rw [QuotientGroup.eq] at h
    have ha : Antitone (M.n • toAdd (ofAdd b.val)) := fun i j hij =>
      nsmul_le_nsmul_right (b.property.1 hij) _
    exact ⟨_, (M.t_inv_mul_κ_mul_t_of_antitone (ofAdd b.val) ha ⟨(k⁻¹ * l).val, h⟩).symm⟩

omit [IsTopologicalGroup G] in
/-- The compact double coset and the model Cartan sum use equivalent indexing quotients. -/
def cartanCornerEquiv (hi : M.κ.range = I.toSubgroup) : (A) ≃ (Q) :=
  Equiv.ofBijective (fun x => QuotientGroup.mk (M.integralInto I hi x.out)) (by
    constructor
    · intro x y he
      have h := (M.integralInto_mk_eq_iff b I hi x.out y.out).mp he
      rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at h
    · intro y
      have h : (y.out : G) ∈ M.κ.range := by rw [hi]; exact y.out.property
      obtain ⟨k, hk⟩ := h
      refine ⟨QuotientGroup.mk k, ?_⟩
      change QuotientGroup.mk (M.integralInto I hi (QuotientGroup.mk k : A).out) = y
      have h' : M.integralInto I hi k = y.out := Subtype.ext hk
      exact ((M.integralInto_mk_eq_iff b I hi _ k).mpr (QuotientGroup.out_eq' _)).trans
        ((congrArg QuotientGroup.mk h').trans (QuotientGroup.out_eq' _)))

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
  (x : fixedVectors ρ I.toSubgroup) (L : V →ₗ[ℂ] ℂ)
  (ω : Multiplicative (Fin (m + 1) → ℤ) →* ℂˣ)
  (hx : ∀ g, L (ρ g x) = M.sphericalVector ω g)

include hi hx in
omit [IsTopologicalGroup G] in
theorem cartanSum_eq_finsum :
    M.cartanSum b ω = ∑ᶠ q : Q, L (ρ ((q.out : G) * t) x) := by
  rw [← finsum_comp_equiv (M.cartanCornerEquiv b I hi)]
  apply finsum_congr
  intro a
  let k := M.integralInto I hi a.out
  let l := (M.cartanCornerEquiv b I hi a).out
  have he : (QuotientGroup.mk l : Q) = QuotientGroup.mk k := QuotientGroup.out_eq' _
  have hm : (t)⁻¹ * ((l : G)⁻¹ * k) * t ∈ I := (QuotientGroup.eq.mp he)
  have hm' : ((l : G) * t)⁻¹ * ((k : G) * t) ∈ I := by
    rw [mul_inv_rev, mul_assoc, ← mul_assoc (l : G)⁻¹, ← mul_assoc]
    exact hm
  have hv : ρ (((l : G) * t)⁻¹ * ((k : G) * t)) x = x := x.property ⟨_, hm'⟩
  rw [← hx]
  change L (ρ ((k : G) * t) x) = L (ρ ((l : G) * t) x)
  apply congrArg L
  simpa only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] using
    congrArg (ρ ((l : G) * t)) hv

variable [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] (μ : Measure G) [μ.IsHaarMeasure] (hI : IsCompact (I : Set G))
  (ha : IsAdmissible ρ) (hd : Module.finrank ℂ (fixedVectors ρ I.toSubgroup) = 1)

include hi hx in
/-- A normalized spherical coefficient realizes the corner character as the Cartan sum. -/
theorem cornerCharacter_eq_cartanSum (h1 : L x = 1) :
    kpSphericalCornerCharacter μ ρ ha I hI hd (doubleCoset I hI μ (t)) = M.cartanSum b ω := by
  have := finite_quotient_conjIntersectionSubgroup I hI (t)
  let := Fintype.ofFinite (Q)
  have he := congrArg (fun y : fixedVectors ρ I.toSubgroup => L y)
    (cornerAction_eq_distribution_smul μ ρ ha I hI hd (doubleCoset I hI μ (t)) x)
  change L (integratedAction μ ρ ha.1
    ((μ.real (I : Set G) : ℂ)⁻¹ • TestFunction.doubleCosetIndicator I hI (t)) x) =
    L (kpSphericalCornerCharacter μ ρ ha I hI hd (doubleCoset I hI μ (t)) • (x : V)) at he
  rw [map_smul, LinearMap.smul_apply,
    integratedAction_doubleCosetIndicator_of_mem_fixedVectors μ ρ ha.1 I hI (t) x.property,
    smul_smul, show (μ.real (I : Set G) : ℂ)⁻¹ * ((μ (I : Set G)).toReal : ℂ) = 1 from
      inv_mul_cancel₀ (HeckeAlgebra.compactOpen_complex_mass_ne_zero μ I hI),
    one_smul, map_sum, map_smul, h1, smul_eq_mul, mul_one] at he
  rw [M.cartanSum_eq_finsum b I hi ρ x L ω hx, finsum_eq_sum_of_fintype]
  exact he.symm

end Langlands.KazhdanPatterson.CoverSphericalModel
