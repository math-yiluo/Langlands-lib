import Langlands.HarmonicAnalysis.EulerPoincare.LieAlgebraFunctionStatement
import Langlands.HarmonicAnalysis.UnitConjugation.DivisionIntegers
import Langlands.Algebra.DivisionTraceDual
import Langlands.HarmonicAnalysis.UnitConjugation.DegreeWindowUnfolding

/-! # The degree on an elliptic torus of `GL_m(D)`

For a field `T` of degree `m d` over a nonarchimedean local field `K`, embedded as a
`K`-subalgebra of `M_m(D)` (`D` central division of reduced degree `d`), the degree `matDeg` of
the image of a unit `τ` of `T` is the order of its norm `N_{T/K}(τ)`. The kernel of this degree is
the compact open group `normOneUnits K T`, and when the degrees of `Tˣ` are the multiples of
`h > 0` the subgroup `Kˣ · normOneUnits K T` has index `[T : K] / h` in `Tˣ`.
-/

noncomputable section

open Matrix Langlands.CentralDivision ValuativeRel

namespace Langlands.HarmonicAnalysis.EulerPoincare

universe u

section Generic

/-- A homomorphism from a group to `ℤ` taking a positive value has image `h ℤ` for some
`h > 0`. -/
theorem exists_pos_generator {G : Type*} [Group G] (ψ : G → ℤ)
    (hmul : ∀ a b, ψ (a * b) = ψ a + ψ b) {g₀ : G} (hg₀ : 0 < ψ g₀) :
    ∃ h : ℕ, 0 < h ∧ (∀ g, (h : ℤ) ∣ ψ g) ∧ ∃ g₁, ψ g₁ = h := by
  classical
  have hex : ∃ k : ℕ, 0 < k ∧ ∃ g, ψ g = k := ⟨(ψ g₀).toNat, by omega, g₀, by omega⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, fun g => ?_, (Nat.find_spec hex).2⟩
  obtain ⟨g₁, hg₁⟩ := (Nat.find_spec hex).2
  set h := Nat.find hex
  have hh : 0 < (h : ℤ) := by exact_mod_cast (Nat.find_spec hex).1
  have hzpow : ∀ (x : G) (k : ℤ), ψ (x ^ k) = k * ψ x :=
    Langlands.HarmonicAnalysis.UnitConjugation.deg_zpow ψ hmul
  have hr : ψ (g * g₁ ^ (-(ψ g / h))) = ψ g % h := by
    rw [hmul, hzpow, hg₁]
    have := Int.emod_add_mul_ediv (ψ g) h
    linarith
  by_contra hndvd
  have hpos : 0 < ψ g % h := by
    rcases (Int.emod_nonneg (ψ g) hh.ne').lt_or_eq with hlt | heq
    · exact hlt
    · exact absurd (Int.dvd_of_emod_eq_zero heq.symm) hndvd
  have hlt : (ψ g % h).toNat < h := by
    have := Int.emod_lt_of_pos (ψ g) hh
    omega
  exact Nat.find_min hex hlt ⟨by omega, _, by rw [hr]; omega⟩

/-- Let `ψ : G → ℤ` be a homomorphism whose values are the multiples of `h > 0`, let `N` be its
kernel, and let `A` be a subgroup with `ψ(A) = n ℤ`, where `n > 0` and `h ∣ n`. Then `A N` has index `n / h`
in `G`. -/
theorem index_sup_eq_div {G : Type*} [Group G] (ψ : G → ℤ)
    (hmul : ∀ a b, ψ (a * b) = ψ a + ψ b) (A N : Subgroup G) (hN : ∀ g, g ∈ N ↔ ψ g = 0)
    {n h : ℕ} (hh : 0 < h) (hn : 0 < n) (hhn : h ∣ n) (hdvd : ∀ g, (h : ℤ) ∣ ψ g) {g₁ : G}
    (hg₁ : ψ g₁ = h) (hA : ∀ a ∈ A, (n : ℤ) ∣ ψ a) {a₀ : G} (ha₀ : a₀ ∈ A)
    (hψa₀ : ψ a₀ = n) :
    (A ⊔ N).index = n / h := by
  classical
  have hzpow : ∀ (x : G) (k : ℤ), ψ (x ^ k) = k * ψ x :=
    Langlands.HarmonicAnalysis.UnitConjugation.deg_zpow ψ hmul
  have hone : ψ 1 = 0 := by
    have := hmul 1 1
    rw [one_mul] at this
    omega
  set k := n / h with hk_def
  have hk : 0 < k := Nat.div_pos (Nat.le_of_dvd hn hhn) hh
  have : NeZero k := ⟨hk.ne'⟩
  have hnk : (n : ℤ) = h * k := by exact_mod_cast (Nat.mul_div_cancel' hhn).symm
  have hh' : (h : ℤ) ≠ 0 := by exact_mod_cast hh.ne'
  let χ : G →* Multiplicative (ZMod k) :=
    { toFun := fun g => Multiplicative.ofAdd ((ψ g / h : ℤ) : ZMod k)
      map_one' := by
        rw [hone, Int.zero_ediv, Int.cast_zero, ofAdd_zero]
      map_mul' := fun a b => by
        rw [hmul, Int.add_ediv_of_dvd_left (hdvd a), Int.cast_add, ofAdd_add] }
  have hχ : ∀ g, χ g = Multiplicative.ofAdd ((ψ g / h : ℤ) : ZMod k) := fun _ => rfl
  have hker : χ.ker = A ⊔ N := by
    apply le_antisymm
    · intro g hg
      rw [MonoidHom.mem_ker, hχ, ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd] at hg
      obtain ⟨c, hc⟩ := hg
      obtain ⟨e, he⟩ := hdvd g
      rw [he, Int.mul_ediv_cancel_left _ hh'] at hc
      have hψg : ψ g = n * c := by rw [he, hc, hnk]; ring
      have hmem : a₀ ^ (-c) * g ∈ N := by
        rw [hN, hmul, hzpow, hψa₀, hψg]
        ring
      have hg' : g = a₀ ^ c * (a₀ ^ (-c) * g) := by
        rw [← mul_assoc, ← _root_.zpow_add, add_neg_cancel, zpow_zero, one_mul]
      rw [hg']
      exact Subgroup.mul_mem_sup (Subgroup.zpow_mem _ ha₀ c) hmem
    · refine sup_le (fun a ha => ?_) (fun g hg => ?_)
      · obtain ⟨c, hc⟩ := hA a ha
        rw [MonoidHom.mem_ker, hχ, hc, hnk, mul_assoc, Int.mul_ediv_cancel_left _ hh',
          ofAdd_eq_one, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
      · rw [MonoidHom.mem_ker, hχ, (hN g).mp hg, Int.zero_ediv, Int.cast_zero, ofAdd_zero]
  have hsurj : Function.Surjective χ := by
    intro z
    refine ⟨g₁ ^ ((Multiplicative.toAdd z).val : ℤ), ?_⟩
    rw [hχ, hzpow, hg₁, Int.mul_ediv_cancel _ hh', Int.cast_natCast, ZMod.natCast_zmod_val,
      ofAdd_toAdd]
  rw [← hker, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

end Generic

section Order

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

theorem ordK_pow {a : K} (ha : a ≠ 0) (k : ℕ) : ordK K (a ^ k) = k * ordK K a := by
  induction k with
  | zero => simp [ordK_one]
  | succ k ih =>
    rw [pow_succ, ordK_mul (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem ordK_eq_zero_iff {a : K} (ha : a ≠ 0) : ordK K a = 0 ↔ valuation K a = 1 := by
  rw [ordK, neg_eq_zero]
  constructor
  · intro h
    have hx := valueGroupWithZeroIsoInt_ne_zero ha
    have := WithZero.exp_log hx
    rw [h, WithZero.exp_zero] at this
    exact (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).injective
      (this.symm.trans (map_one _).symm)
  · intro h
    rw [h, map_one, WithZero.log_one]

end Order

section NormOne

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (T : Type u) [Field T] [Algebra K T] [FiniteDimensional K T]

variable {K T} in
omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [FiniteDimensional K T] in
theorem mem_normOneUnits_iff_valuation {τ : Tˣ} :
    τ ∈ normOneUnits K T ↔ valuation K (Algebra.norm K (τ : T)) = 1 := by
  rw [normOneUnits, MonoidHom.mem_ker, Units.ext_iff]
  rfl

variable {K T} in
/-- A unit of `T` lies in `normOneUnits K T` exactly when its norm has order zero. -/
theorem mem_normOneUnits_iff {τ : Tˣ} :
    τ ∈ normOneUnits K T ↔ ordK K (Algebra.norm K (τ : T)) = 0 := by
  rw [mem_normOneUnits_iff_valuation,
    ordK_eq_zero_iff ((Algebra.norm_ne_zero_iff).mpr τ.ne_zero)]

/-- `normOneUnits K T` is the unit group of the ring of integers `divisionIntegers T`. -/
theorem normOneUnits_eq_units :
    (normOneUnits K T : Set Tˣ) =
      ((UnitConjugation.divisionIntegers (F := K) T).toSubmonoid.units : Set Tˣ) := by
  ext τ
  rw [SetLike.mem_coe, SetLike.mem_coe, Submonoid.mem_units_iff, Subring.mem_toSubmonoid,
    Subring.mem_toSubmonoid, UnitConjugation.mem_divisionIntegers,
    UnitConjugation.mem_divisionIntegers, UnitConjugation.divisionNormValuation_apply,
    UnitConjugation.divisionNormValuation_apply, mem_normOneUnits_iff_valuation]
  have hv : valuation K (Algebra.norm K ((τ⁻¹ : Tˣ) : T)) *
      valuation K (Algebra.norm K (τ : T)) = 1 := by
    rw [← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
  constructor
  · intro h
    refine ⟨h.le, ?_⟩
    rw [h, mul_one] at hv
    exact hv.le
  · rintro ⟨h1, h2⟩
    refine le_antisymm h1 ?_
    calc (1 : ValueGroupWithZero K) = _ := hv.symm
      _ ≤ 1 * valuation K (Algebra.norm K (τ : T)) := by gcongr
      _ = _ := one_mul _

/-- The group `normOneUnits K T` is compact. -/
theorem isCompact_normOneUnits [TopologicalSpace T] [IsModuleTopology K T] :
    IsCompact (normOneUnits K T : Set Tˣ) := by
  have : IsTopologicalRing T := IsModuleTopology.isTopologicalRing K T
  have : T2Space T :=
    T2Space.of_injective_continuous (Module.finBasis K T).equivFun.injective
      (IsModuleTopology.continuous_of_linearMap (R := K) (Module.finBasis K T).equivFun.toLinearMap)
  rw [normOneUnits_eq_units]
  exact Submonoid.units_isCompact (S := (UnitConjugation.divisionIntegers (F := K) T).toSubmonoid)
    (UnitConjugation.isCompact_divisionIntegers T)

/-- The group `normOneUnits K T` is open. -/
theorem isOpen_normOneUnits [TopologicalSpace T] [IsModuleTopology K T] :
    IsOpen (normOneUnits K T : Set Tˣ) := by
  have : IsTopologicalRing T := IsModuleTopology.isTopologicalRing K T
  have hR := UnitConjugation.isOpen_divisionIntegers (F := K) T
  have heq : (normOneUnits K T : Set Tˣ) =
      Units.val ⁻¹' (UnitConjugation.divisionIntegers (F := K) T : Set T) ∩
        (fun u : Tˣ => ((u⁻¹ : Tˣ) : T)) ⁻¹'
          (UnitConjugation.divisionIntegers (F := K) T : Set T) := by
    rw [normOneUnits_eq_units]
    ext u
    exact Submonoid.mem_units_iff _ _
  rw [heq]
  exact (Units.continuous_val.isOpen_preimage _ hR).inter
    (Units.continuous_coe_inv.isOpen_preimage _ hR)

end NormOne

section Torus

variable {K D : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [DivisionRing D] [Algebra K D]
  [FiniteDimensional K D] [Algebra.IsCentral K D] {m : ℕ}
  {T : Type u} [Field T] [Algebra K T] [FiniteDimensional K T]

/-- `D^m` as a module over a commutative subalgebra `T` of `M_m(D)`, through an embedding
`ι : T → M_m(D)`. -/
abbrev torusModule (ι : T →ₐ[K] Matrix (Fin m) (Fin m) D) : Module T (Fin m → D) where
  smul τ v := ι τ *ᵥ v
  one_smul v := by
    change ι 1 *ᵥ v = v
    rw [map_one, one_mulVec]
  mul_smul a b v := by
    change ι (a * b) *ᵥ v = ι a *ᵥ (ι b *ᵥ v)
    rw [map_mul, mulVec_mulVec]
  smul_zero a := mulVec_zero _
  smul_add a v w := mulVec_add _ _ _
  add_smul a b v := by
    change ι (a + b) *ᵥ v = ι a *ᵥ v + ι b *ᵥ v
    rw [map_add, add_mulVec]
  zero_smul v := by
    change ι 0 *ᵥ v = 0
    rw [map_zero, zero_mulVec]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- For `m > 0`, the column determinant of the image of `τ ∈ T` is `N_{T/K}(τ)^d`, when
`[T : K] = m d` with `d` the reduced degree of `D`. -/
theorem colDet_algHom (hm : 0 < m) (ι : T →ₐ[K] Matrix (Fin m) (Fin m) D)
    (hdim : Module.finrank K T = m * CentralSimple.reducedDegree K D) (τ : T) :
    colDet K D m (ι τ) = Algebra.norm K τ ^ CentralSimple.reducedDegree K D := by
  let _ := torusModule ι
  have : IsScalarTower K T (Fin m → D) := ⟨fun k τ v => by
    change ι (k • τ) *ᵥ v = k • (ι τ *ᵥ v)
    rw [map_smul, smul_mulVec]⟩
  have : Module.Finite T (Fin m → D) := Module.Finite.of_restrictScalars_finite K T _
  have hlin : mulVecLinK (K := K) (ι τ) =
      ((τ • LinearMap.id : (Fin m → D) →ₗ[T] (Fin m → D))).restrictScalars K := by
    ext v
    rfl
  have hr : Module.finrank T (Fin m → D) = CentralSimple.reducedDegree K D := by
    have h1 := Module.finrank_mul_finrank K T (Fin m → D)
    rw [hdim, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, CentralSimple.finrank_eq_reducedDegree_mul_self K D] at h1
    have hd := CentralSimple.reducedDegree_pos K D
    have : m * CentralSimple.reducedDegree K D ≠ 0 := Nat.mul_ne_zero hm.ne' hd.ne'
    have h2 : m * CentralSimple.reducedDegree K D * Module.finrank T (Fin m → D) =
        m * CentralSimple.reducedDegree K D * CentralSimple.reducedDegree K D := by
      rw [h1]
      ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero this) h2
  rw [colDet_apply, hlin, LinearMap.det_restrictScalars, LinearMap.det_smul, LinearMap.det_id,
    mul_one, map_pow, hr]

/-- For `m > 0` and `[T : K] = m d`, with `d` the reduced degree of `D`, the degree of the image of
a unit `τ` of `T` is the order of `N_{T/K}(τ)`. -/
theorem matDeg_units_map_algHom (hm : 0 < m) (ι : T →ₐ[K] Matrix (Fin m) (Fin m) D)
    (hdim : Module.finrank K T = m * CentralSimple.reducedDegree K D) (τ : Tˣ) :
    matDeg K D m (Units.map ι.toMonoidHom τ) = ordK K (Algebra.norm K (τ : T)) := by
  have hN : Algebra.norm K (τ : T) ≠ 0 := (Algebra.norm_ne_zero_iff).mpr τ.ne_zero
  rw [matDeg, colOrd, Units.coe_map]
  change ordK K (colDet K D m (ι (τ : T))) / _ = _
  rw [colDet_algHom hm ι hdim, ordK_pow hN, Int.mul_ediv_cancel_left]
  exact_mod_cast (CentralSimple.reducedDegree_pos K D).ne'

include D in
/-- Suppose the orders of the norms of the units of `T` are exactly the multiples of `h > 0`.
Then `Kˣ · normOneUnits K T` has index `[T : K] / h` in `Tˣ`. -/
theorem index_range_sup_normOneUnits {h : ℕ} (hh : 0 < h)
    (hdvd : ∀ τ : Tˣ, (h : ℤ) ∣ ordK K (Algebra.norm K (τ : T))) {τ₁ : Tˣ}
    (hτ₁ : ordK K (Algebra.norm K (τ₁ : T)) = h) :
    ((Units.map (algebraMap K T : K →* T)).range ⊔ normOneUnits K T).index =
      Module.finrank K T / h := by
  have hNne : ∀ τ : Tˣ, Algebra.norm K (τ : T) ≠ 0 := fun τ =>
    (Algebra.norm_ne_zero_iff).mpr τ.ne_zero
  have hmul : ∀ a b : Tˣ, ordK K (Algebra.norm K ((a * b : Tˣ) : T)) =
      ordK K (Algebra.norm K (a : T)) + ordK K (Algebra.norm K (b : T)) := fun a b => by
    rw [Units.val_mul, map_mul, ordK_mul (hNne a) (hNne b)]
  have hrange : ∀ x : Kˣ, ordK K (Algebra.norm K
      ((Units.map (algebraMap K T : K →* T) x : Tˣ) : T)) =
      Module.finrank K T * ordK K (x : K) := fun x => by
    rw [Units.coe_map, MonoidHom.coe_ofClass, Algebra.norm_algebraMap, ordK_pow x.ne_zero]
  let a : Kˣ := Units.mk0 (baseUniformizer K D) baseUniformizer_ne_zero
  have hψa : ordK K (Algebra.norm K ((Units.map (algebraMap K T : K →* T) a : Tˣ) : T)) =
      Module.finrank K T := by
    rw [hrange, Units.val_mk0, ordK_baseUniformizer, mul_one]
  have hn : 0 < Module.finrank K T := Module.finrank_pos
  have hhn : h ∣ Module.finrank K T := by
    have := hdvd (Units.map (algebraMap K T : K →* T) a)
    rw [hψa] at this
    exact_mod_cast this
  refine index_sup_eq_div (fun τ : Tˣ => ordK K (Algebra.norm K (τ : T))) hmul _ _
    (fun τ => mem_normOneUnits_iff) hh hn hhn hdvd hτ₁ ?_ ⟨a, rfl⟩ hψa
  rintro _ ⟨x, rfl⟩
  exact ⟨_, hrange x⟩

end Torus

end Langlands.HarmonicAnalysis.EulerPoincare
