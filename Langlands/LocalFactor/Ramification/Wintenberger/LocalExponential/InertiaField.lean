import Langlands.Endoscopy.Weighted.LocalExponential.InertiaEstimate
import Langlands.Endoscopy.Weighted.LocalExponential.Residue
import FontaineWintenberger.Ramification.Fields.Inertia
import FontaineWintenberger.Ramification.Lower.Index
import FontaineWintenberger.Ramification.Lower.Tame
import FontaineWintenberger.Ramification.Lower.Wild
import Mathlib.Analysis.Normed.Algebra.Ultra

/-! # The spectral bound over a finite Galois extension -/

noncomputable section

open FontaineWintenberger

namespace Langlands.Endoscopy.Weighted.LocalExp

variable {K : Type*} [NontriviallyNormedField K] [IsPerfectResidueLocalField K]
  {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

local notation "B" => spectralIntegerRing K L
local notation "G" => L ≃ₐ[K] L
local notation "I" => lowerRamificationGroup G (IsLocalRing.maximalIdeal B) 0
local notation "P" => lowerRamificationGroup G (IsLocalRing.maximalIdeal B) 1
local notation "F" => IntermediateField.fixedField I
local notation "A" => Valuation.valuationSubring
  (Valuation.comap (algebraMap F L) (spectralValuation K L))

private theorem inertia_norm {p e : ℕ}
    (he : ∀ z : K, ‖z‖ < 1 → ‖z‖ ^ e ≤ ‖(p : K)‖)
    (y : L) (hfix : ∀ γ : I, γ.val y = y)
    (hy : spectralNorm K L y < 1) : spectralNorm K L y ^ e ≤ ‖(p : K)‖ := by
  let : IsDiscreteValuationRing A := intermediate_spectral_isDiscreteValuationRing K L F
  let z : F := ⟨y, hfix⟩
  let t : A := ⟨z,hy.le⟩
  have ht : t ∈ IsLocalRing.maximalIdeal A := (Valuation.mem_maximalIdeal_iff _ _).mpr hy
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hπ' : ‖(π : K)‖ < 1 := (Valuation.mem_maximalIdeal_iff _ _).mp
    (show π ∈ IsLocalRing.maximalIdeal 𝒪[K] by rw [hπ.maximalIdeal_eq]; exact Ideal.subset_span rfl)
  have hm := map_maximalIdeal_eq_pow_ramificationIdx 𝒪[K] A
  rw [inertia_fixedField_ramificationIdx, pow_one, hπ.maximalIdeal_eq,
    Ideal.map_span, Set.image_singleton] at hm
  rw [← hm, Ideal.mem_span_singleton] at ht
  obtain ⟨u,hu⟩ := ht
  have hy' : y = algebraMap K L (π : K) * algebraMap F L (u : F) :=
    congrArg (fun a : A => algebraMap F L (a : F)) hu
  refine le_trans (pow_le_pow_left₀ (spectralNorm_nonneg _) ?_ e) (he _ hπ')
  have hmul (a b : L) :
      spectralNorm K L (a*b) = spectralNorm K L a * spectralNorm K L b :=
    spectralAlgNorm_mul a b
  rw [hy', hmul, spectralNorm_extends]
  exact mul_le_of_le_one_right (norm_nonneg _) u.property

variable {M : Type*} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {p : ℕ} [Fact p.Prime] {e : ℕ} {R : ℝ}

theorem galois_estimate (a : G →* Module.End ℤ M)
    (hp : ‖(p : K)‖ < 1)
    (he : ∀ z : K, ‖z‖ < 1 → ‖z‖ ^ e ≤ ‖(p : K)‖)
    (hb : ∀ m : ℕ, 0 < m → m.totient ≤ Module.finrank ℤ M → m * e + 1 < p)
    (hr : 0 < R) (hr1 : R < 1) (hrp : R ^ (p - 1) = ‖(p : K)‖)
    (v : M → L) (h0 : v 0 = 0)
    (hs : ∀ x y, spectralNorm K L (v x) < 1 → spectralNorm K L (v y) < 1 →
      spectralNorm K L (v (x-y)) ≤ max (spectralNorm K L (v x)) (spectralNorm K L (v y)))
    (hm : ∀ k : ℕ, p.Coprime k → ∀ x, spectralNorm K L (v x) < 1 →
      spectralNorm K L (v (k • x)) = spectralNorm K L (v x))
    (heq : ∀ γ x, v (a γ x) = γ (v x))
    (x : M) (hx : spectralNorm K L (v x) < 1) : spectralNorm K L (v x) < R := by
  let : NormedField L := spectralNorm.normedField K L
  let : NormedAlgebra K L := spectralNorm.normedAlgebra K L
  let : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra K
  have hpn : ‖(p : L)‖ = ‖(p : K)‖ := by
    rw [← map_natCast (algebraMap K L), norm_algebraMap']
  let : CharP (IsLocalRing.ResidueField B) p := residue_char (hpn.trans_lt hp)
  let : PerfectField (IsLocalRing.ResidueField B) := Algebra.IsAlgebraic.perfectField 𝓀[K]
  let W := (P).subgroupOf I
  let : IsCyclic (I ⧸ W) := isCyclic_tameInertiaQuotient G p
  have hw : IsPGroup p W := by
    intro w
    obtain ⟨k,hk⟩ := lowerRamificationGroup_one_isPGroup G p («B» := B) ⟨w.val.val,w.property⟩
    have hk' := congrArg Subtype.val hk
    exact ⟨k, Subtype.ext (Subtype.ext hk')⟩
  refine inertia_estimate (a.comp (I).subtype) W hw (fun γ => γ.val.toRingEquiv)
    (fun γ y => (spectralNorm_eq_of_equiv γ.val y).symm)
    e ?_ hb hr hr1 (hrp.trans hpn.symm) v h0 hs hm (fun γ => heq γ.val) x hx
  intro y hfix hy
  rw [hpn]
  exact inertia_norm he y hfix hy

variable (hp : ‖(p : K)‖ < 1)
    (he : ∀ z : K, ‖z‖ < 1 → ‖z‖ ^ e ≤ ‖(p : K)‖)
    (hb : ∀ m : ℕ, 0 < m → m.totient ≤ Module.finrank ℤ M → m * e + 1 < p)
    (hr : 0 < R) (hr1 : R < 1) (hrp : R ^ (p - 1) = ‖(p : K)‖)

include hp he hb hr hr1 hrp in
theorem additive_estimate (a : G →* Module.End ℤ M) (v : M →+ L)
    (heq : ∀ (γ : G) x, v (a γ x) = γ (v x))
    (x : M) (hx : spectralNorm K L (v x) < 1) : spectralNorm K L (v x) < R := by
  let : NormedField L := spectralNorm.normedField K L
  let : NormedAlgebra K L := spectralNorm.normedAlgebra K L
  let : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra K
  refine galois_estimate a hp he hb hr hr1 hrp v (map_zero v) ?_ ?_ heq x hx
  · intro u w _ _
    rw [map_sub]
    change ‖v u - v w‖ ≤ max ‖v u‖ ‖v w‖
    simpa only [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max (v u) (-(v w))
  · intro k hk y _
    have h : ‖(k : K)‖ = 1 :=
      le_antisymm (IsUltrametricDist.norm_natCast_le_one K k)
        (le_of_not_gt (fun hn => (Fact.out : p.Prime).coprime_iff_not_dvd.mp hk
          ((norm_nat_lt_one hp _).mpr hn)))
    change ‖v (k • y)‖ = ‖v y‖
    rw [map_nsmul, nsmul_eq_mul, norm_mul, ← map_natCast (algebraMap K L),
      norm_algebraMap', h, one_mul]

include hp he hb hr hr1 hrp in
theorem multiplicative_estimate (a : G →* Module.End ℤ M) (v : M →+ Additive Lˣ)
    (heq : ∀ (γ : G) x, ((v (a γ x)).toMul : L) = γ ((v x).toMul : L))
    (x : M) (hx : spectralNorm K L ((v x).toMul - 1 : L) < 1) :
    spectralNorm K L ((v x).toMul - 1 : L) < R := by
  let : NormedField L := spectralNorm.normedField K L
  let : NormedAlgebra K L := spectralNorm.normedAlgebra K L
  let : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra K
  have hp' : ‖(p : L)‖ < 1 := by rw [← map_natCast (algebraMap K L), norm_algebraMap']; exact hp
  refine galois_estimate a hp he hb hr hr1 hrp (fun y => ((v y).toMul : L) - 1)
    (by simp) ?_ ?_ ?_ x hx
  · intro u w _ hw
    rw [map_sub, toMul_sub, Units.val_div_eq_div_val]
    exact norm_div_sub_one (z := ((v u).toMul : L)) (w := ((v w).toMul : L)) hw
  · intro k hk y hy
    rw [map_nsmul, toMul_nsmul, Units.val_pow_eq_pow_val]
    exact norm_pow_sub_one hp' k hk (z := ((v y).toMul : L)) hy
  · intro γ y
    rw [map_sub, map_one, heq]

end Langlands.Endoscopy.Weighted.LocalExp
