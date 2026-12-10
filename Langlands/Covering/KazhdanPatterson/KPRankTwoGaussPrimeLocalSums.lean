import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussPrimeLocalTerms

/-! # Local Gauss sums at a prime and at the places prime to it -/

noncomputable section

set_option autoImplicit false

open Filter Topology IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.Global Langlands.Global.CompletionPadic Langlands.Global.HeckeDivisor
open Langlands.Global.HeckeFunctionalEquation
open Langlands.KTheory Langlands.ClassFieldTheory.Local ValuativeRel
open Langlands.GaloisCohomology (unitsPow mem_unitsPow)
open GlobalClassFieldTheory.Reciprocity
open scoped NumberField nonZeroDivisors RestrictedProduct

universe u

namespace Langlands.KazhdanPatterson.KPRankTwoGaussPrime

open KPRankTwoGaussFactor

variable {K : Type u} [Field K] [NumberField K]

local notation "R[" S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

section Bridge

theorem sum_filter_isUnit_eq_unitSum {S : Finset (FinitePlace K)} {w : FinitePlace K}
    {hw : w ∉ S} {k : ℕ} {I : Ideal R[S]} (hI : I = valIdeal S w hw k)
    {_ : Fintype (R[S] ⧸ I)} {_ : DecidablePred fun y : R[S] ⧸ I => IsUnit y} (F : K → ℂ) :
    ∑ y ∈ Finset.univ.filter (fun y : R[S] ⧸ I => IsUnit y), F (residueLift y : K) =
      unitSum S w hw k F := by
  subst hI
  unfold unitSum
  rw [finsum_eq_sum_of_fintype]
  exact Finset.sum_subtype _
    (fun y => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
    (fun y : R[S] ⧸ valIdeal S w hw k => F ((residueLift y : R[S]) : K))

variable {n : ℕ} [NeZero n] (hζ : (primitiveRoots n K).Nonempty)

/-- The local Gauss sum at a finite place outside `S`, extended by `1` on `S`. -/
def gaussLocal (S : Finset (FinitePlace K)) (ε : rootsOfUnity n K →* ℂˣ)
    (ψ : AddChar (Adeles K) Circle) (X : K) (c : R[S]) (hc : c ≠ 0) (w : FinitePlace K) : ℂ := by
  classical
  exact if hw : w ∈ S then 1 else
    unitSum S w hw (localOrder c hc w) (localTermFun hζ ε ψ X (unitOf c hc) w)

theorem gaussLocal_of_not_mem {S : Finset (FinitePlace K)} (ε : rootsOfUnity n K →* ℂˣ)
    (ψ : AddChar (Adeles K) Circle) (X : K) (c : R[S]) (hc : c ≠ 0) {w : FinitePlace K}
    (hw : w ∉ S) :
    gaussLocal hζ S ε ψ X c hc w =
      unitSum S w hw (localOrder c hc w) (localTermFun hζ ε ψ X (unitOf c hc) w) := by
  classical
  simp only [gaussLocal, dite_eq_right hw]

theorem localGaussSum_eq_gaussLocal {S : Finset (FinitePlace K)} (ε : rootsOfUnity n K →* ℂˣ)
    (ψ : AddChar (Adeles K) Circle) (X c : R[S]) (hc : c ≠ 0)
    (v : ↥(divisorPlaces S (unitOf c hc))) :
    localGaussSum hζ ε ψ X c hc v = gaussLocal hζ S ε ψ (X : K) c hc v.1 := by
  have hvS := not_mem_of_mem_divisorPlaces c hc v.2
  rw [gaussLocal_of_not_mem hζ ε ψ _ c hc hvS]
  unfold localGaussSum
  exact sum_filter_isUnit_eq_unitSum (localIdeal_eq_valIdeal c hc hvS)
    (localTermFun hζ ε ψ (X : K) (unitOf c hc) v.1)

/-- The restricted Gauss sum as a product of local Gauss sums over the divisor of `c`. -/
theorem kpRestrictedGaussSum_eq_prod_gaussLocal {S : Finset (FinitePlace K)}
    (htame : ∀ v ∉ S, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (ε : rootsOfUnity n K →* ℂˣ) {ψ : AddChar (Adeles K) Circle}
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (X c : R[S]) (hc : c ≠ 0) (T : Finset R[S])
    (hT : IsKPRestrictedGaussRepresentativeSet ψ S (X : K) c T) :
    kpRestrictedGaussSum hζ ε ψ S (X : K) c hc T =
      ∏ w ∈ divisorPlaces S (unitOf c hc), gaussLocal hζ S ε ψ (X : K) c hc w := by
  rw [kpRestrictedGaussSum_eq_prod_localGaussSum hζ htame ε hψ X c hc T hT,
    ← Finset.prod_coe_sort (divisorPlaces S (unitOf c hc))]
  exact Finset.prod_congr rfl fun v _ => localGaussSum_eq_gaussLocal hζ ε ψ X c hc v

end Bridge

section Steps

variable {n : ℕ} [NeZero n] (hζ : (primitiveRoots n K).Nonempty)
variable {S : Finset (FinitePlace K)}

theorem ne_zero_of_valuation_eq_one {w : FinitePlace K} {d : K} (hd : w.valuation K d = 1) :
    d ≠ 0 := fun h => by rw [h, map_zero] at hd; exact zero_ne_one hd

/-- A factor of the modulus that is a unit at `w` does not change the local sum at `w`,
up to the corresponding change of `X`. -/
theorem unitSum_localTermFun_mul_modulus (ε : rootsOfUnity n K →* ℂˣ)
    (ψ : AddChar (Adeles K) Circle) (X : K) {b : Kˣ} (c : Kˣ) {w : FinitePlace K} (hw : w ∉ S)
    (htame : Sum.inl w ∈ kpNumberFieldTamePlaces (K := K) n)
    (hb : w.valuation K (b : K) = 1) {k : ℕ} (hk : 1 ≤ k) :
    unitSum S w hw k (localTermFun hζ ε ψ X (b * c) w) =
      unitSum S w hw k (localTermFun hζ ε ψ (X / b) c w) := by
  refine unitSum_congr hk fun d hd => ?_
  rw [localTermFun_mul_modulus hζ ε ψ X b c w (ne_zero_of_valuation_eq_one hd),
    localPairing_of_valuation_eq_one hζ w htame hb (by rwa [Units.val_mk0]), map_one,
    Units.val_one, one_mul]

/-- The substitution `d ↦ a d` by a unit `a` at `w` twists the local sum by `ε((c, a)_w)`. -/
theorem unitSum_localTermFun_twist (ε : rootsOfUnity n K →* ℂˣ)
    {ψ : AddChar (Adeles K) Circle} (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (X : K)
    (c : Kˣ) {w : FinitePlace K} (hw : w ∉ S)
    (htame : Sum.inl w ∈ kpNumberFieldTamePlaces (K := K) n) {a : Kˣ}
    (ha : w.valuation K (a : K) = 1) {k : ℕ} (hk : 1 ≤ k)
    (hXc : w.valuation K X * WithZero.exp (-(k : ℤ)) ≤ w.valuation K (c : K)) :
    unitSum S w hw k (localTermFun hζ ε ψ X c w) =
      ((ε (localPairing hζ w c a) : ℂˣ) : ℂ) *
        unitSum S w hw k (localTermFun hζ ε ψ (X * a) c w) := by
  rw [← unitSum_comp_mul hk ha (localTermFun_isLocallyConstantAt hζ ε hψ X c hw htame hk hXc),
    ← unitSum_mul_left]
  exact unitSum_congr hk fun d hd =>
    localTermFun_mul_arg hζ ε ψ X c w a (ne_zero_of_valuation_eq_one hd)

/-- The local sum at a place `w` where `π` is a unit, for the modulus `π ^ k c₀`. -/
theorem unitSum_cofactor (ε : rootsOfUnity n K →* ℂˣ) {ψ : AddChar (Adeles K) Circle}
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (X : K) (π c₀ : Kˣ) {w : FinitePlace K}
    (hw : w ∉ S) (htame : Sum.inl w ∈ kpNumberFieldTamePlaces (K := K) n)
    (hπw : w.valuation K (π : K) = 1) {e : ℕ} (he : 1 ≤ e)
    (hc₀ : w.valuation K (c₀ : K) = WithZero.exp (-(e : ℤ))) (hX : w.valuation K X ≤ 1)
    (k : ℕ) :
    unitSum S w hw e (localTermFun hζ ε ψ X (π ^ k * c₀) w) =
      ((ε (localPairing hζ w c₀ π) : ℂˣ) : ℂ) ^ k *
        unitSum S w hw e (localTermFun hζ ε ψ X c₀ w) := by
  have hπk : w.valuation K ((π ^ k : Kˣ) : K) = 1 := by
    rw [Units.val_pow_eq_pow_val, map_pow, hπw, one_pow]
  have hXk : w.valuation K (X / ((π ^ k : Kˣ) : K)) ≤ 1 := by
    rw [map_div₀, hπk, div_one]
    exact hX
  rw [unitSum_localTermFun_mul_modulus hζ ε ψ X c₀ hw htame hπk he,
    unitSum_localTermFun_twist hζ ε hψ _ c₀ hw htame hπk he
      (by rw [hc₀]; exact mul_le_of_le_one_left' hXk),
    div_mul_cancel₀ _ (Units.ne_zero _), localPairing_pow_right, map_pow,
    Units.val_pow_eq_pow_val]

/-- Changing `X` by a power of a unit `π` at `w` twists the local sum at `w`. -/
theorem unitSum_cofactor_shift (ε : rootsOfUnity n K →* ℂˣ) {ψ : AddChar (Adeles K) Circle}
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (X : K) (π c₀ : Kˣ) {w : FinitePlace K}
    (hw : w ∉ S) (htame : Sum.inl w ∈ kpNumberFieldTamePlaces (K := K) n)
    (hπw : w.valuation K (π : K) = 1) {e : ℕ} (he : 1 ≤ e)
    (hc₀ : w.valuation K (c₀ : K) = WithZero.exp (-(e : ℤ))) (hX : w.valuation K X ≤ 1)
    (m : ℤ) :
    unitSum S w hw e (localTermFun hζ ε ψ X c₀ w) =
      ((ε (localPairing hζ w c₀ π) : ℂˣ) : ℂ) ^ m *
        unitSum S w hw e (localTermFun hζ ε ψ (X * (π : K) ^ m) c₀ w) := by
  have hπm : w.valuation K ((π ^ m : Kˣ) : K) = 1 := by
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hπw, one_zpow]
  rw [unitSum_localTermFun_twist hζ ε hψ X c₀ hw htame hπm he
      (by rw [hc₀]; exact mul_le_of_le_one_left' hX),
    localPairing_zpow_right, map_zpow, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val]

end Steps

section Prime

variable {n : ℕ} [NeZero n] (hζ : (primitiveRoots n K).Nonempty)
variable {S : Finset (FinitePlace K)} {v : FinitePlace K}

theorem valuation_pow_mul {π c₀ : Kˣ} (hπ : v.valuation K (π : K) = WithZero.exp (-1))
    (hc₀ : v.valuation K (c₀ : K) = 1) (k : ℕ) :
    v.valuation K ((π ^ k * c₀ : Kˣ) : K) = WithZero.exp (-(k : ℤ)) := by
  rw [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, hπ, hc₀, mul_one,
    ← WithZero.exp_nsmul]
  congr 1
  simp

/-- On the units at `v`, the local factor for the modulus `π ^ k c₀` is a residue symbol
times an additive phase. -/
theorem localTermFun_prime (ε : rootsOfUnity n K →* ℂˣ) (ψ : AddChar (Adeles K) Circle)
    (X : K) (π c₀ : Kˣ) (htame : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (hc₀ : v.valuation K (c₀ : K) = 1) (k : ℕ) (d : Kˣ) (hd : v.valuation K (d : K) = 1) :
    localTermFun hζ ε ψ X (π ^ k * c₀) v d =
      ((ε (localPairing hζ v π d ^ k) : ℂˣ) : ℂ) *
        phase ψ v (X * d / ((π ^ k * c₀ : Kˣ) : K)) := by
  rw [localTermFun_of_ne_zero hζ ε ψ X _ v d.ne_zero,
    show Units.mk0 (d : K) d.ne_zero = d from Units.ext rfl, localPairing_mul_left,
    localPairing_pow_left, localPairing_of_valuation_eq_one hζ v htame hc₀ hd, mul_one]

theorem phase_prime_eq_one {ψ : AddChar (Adeles K) Circle}
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (hvS : v ∉ S) {X : K} {π c₀ : Kˣ}
    (hπ : v.valuation K (π : K) = WithZero.exp (-1)) (hc₀ : v.valuation K (c₀ : K) = 1)
    {ℓ k : ℕ} (hX : v.valuation K X = WithZero.exp (-(ℓ : ℤ))) (hkℓ : k ≤ ℓ) {d : K}
    (hd : v.valuation K d = 1) :
    phase ψ v (X * d / ((π ^ k * c₀ : Kˣ) : K)) = 1 := by
  refine phase_eq_one hψ hvS ?_
  rw [map_div₀, map_mul, hd, mul_one, valuation_pow_mul hπ hc₀, hX,
    div_le_one₀ (WithZero.exp_pos), WithZero.exp_le_exp]
  omega

/-- Case `n ∣ k ≤ ℓ`: the local sum at `v` counts the units. -/
theorem unitSum_prime_of_dvd (ε : rootsOfUnity n K →* ℂˣ) {ψ : AddChar (Adeles K) Circle}
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (hvS : v ∉ S)
    (htame : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) (X : K) (π c₀ : Kˣ)
    (hπ : v.valuation K (π : K) = WithZero.exp (-1)) (hc₀ : v.valuation K (c₀ : K) = 1)
    {ℓ k : ℕ} (hX : v.valuation K X = WithZero.exp (-(ℓ : ℤ))) (hk : 1 ≤ k) (hkℓ : k ≤ ℓ)
    (hnk : n ∣ k) :
    unitSum S v hvS k (localTermFun hζ ε ψ X (π ^ k * c₀) v) =
      ((Ideal.absNorm v.asIdeal ^ k - Ideal.absNorm v.asIdeal ^ (k - 1) : ℕ) : ℂ) := by
  rw [← unitSum_one (hw := hvS) hk]
  refine unitSum_congr hk fun d hd => ?_
  obtain ⟨m, rfl⟩ := hnk
  have h := localTermFun_prime hζ ε ψ X π c₀ htame hc₀ (n * m)
    (Units.mk0 d (ne_zero_of_valuation_eq_one hd)) hd
  rw [Units.val_mk0] at h
  rw [h, phase_prime_eq_one hψ hvS hπ hc₀ hX hkℓ hd, pow_mul, localPairing_pow_n, one_pow,
    map_one, Units.val_one, mul_one]

/-- Case `k ≤ ℓ` with a unit `a` whose residue symbol to the power `k` is nontrivial: the local
sum at `v` vanishes. -/
theorem unitSum_prime_eq_zero_of_witness (ε : rootsOfUnity n K →* ℂˣ)
    {ψ : AddChar (Adeles K) Circle} (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (hvS : v ∉ S)
    (htame : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) (X : K) (π c₀ : Kˣ)
    (hπ : v.valuation K (π : K) = WithZero.exp (-1)) (hc₀ : v.valuation K (c₀ : K) = 1)
    {ℓ k : ℕ} (hX : v.valuation K X = WithZero.exp (-(ℓ : ℤ))) (hk : 1 ≤ k) (hkℓ : k ≤ ℓ)
    {a : Kˣ} (ha : v.valuation K (a : K) = 1) (hne : ε (localPairing hζ v π a ^ k) ≠ 1) :
    unitSum S v hvS k (localTermFun hζ ε ψ X (π ^ k * c₀) v) = 0 := by
  have hX1 : v.valuation K X ≤ 1 := by
    rw [hX, ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  have hLC := localTermFun_isLocallyConstantAt hζ ε hψ X (π ^ k * c₀) hvS htame hk
    (by rw [valuation_pow_mul hπ hc₀]; exact mul_le_of_le_one_left' hX1)
  have hF (d : Kˣ) (hd : v.valuation K (d : K) = 1) :
      localTermFun hζ ε ψ X (π ^ k * c₀) v d = ((ε (localPairing hζ v π d ^ k) : ℂˣ) : ℂ) := by
    rw [localTermFun_prime hζ ε ψ X π c₀ htame hc₀ k d hd,
      phase_prime_eq_one hψ hvS hπ hc₀ hX hkℓ hd, mul_one]
  refine unitSum_eq_zero_of_mul S v hvS k
    (z := ((ε (localPairing hζ v π a ^ k) : ℂˣ) : ℂ)) (fun h => hne (Units.val_eq_one.mp h)) ?_
  conv_lhs => rw [← unitSum_comp_mul hk ha hLC]
  rw [← unitSum_mul_left]
  refine unitSum_congr hk fun d hd => ?_
  let d' : Kˣ := Units.mk0 d (ne_zero_of_valuation_eq_one hd)
  have had : v.valuation K ((a * d' : Kˣ) : K) = 1 := by
    rw [Units.val_mul, map_mul, ha, Units.val_mk0, hd, one_mul]
  have h1 := hF (a * d') had
  have h2 := hF d' (by rw [Units.val_mk0]; exact hd)
  rw [Units.val_mul, Units.val_mk0] at h1
  rw [Units.val_mk0] at h2
  rw [h1, h2, localPairing_mul_right, mul_pow, map_mul, Units.val_mul]

/-- A nontrivial value of the additive phase, from the conductor of `ψ` at `v`. -/
theorem exists_phase_ne_one {ψ : AddChar (Adeles K) Circle}
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (hvS : v ∉ S) {z : K}
    (hz : v.valuation K z = WithZero.exp 1) :
    ∃ s : 𝓞 K, phase ψ v (z * algebraMap (𝓞 K) K s) ≠ 1 := by
  classical
  set x := algebraMap K (FiniteCompletion K v) z with hxdef
  have hxv : Valued.v x = WithZero.exp 1 := (valuedAdicCompletion_eq_valuation' v z).trans hz
  have hx : x ∉ v.adicCompletionIntegers K := by
    rw [mem_adicCompletionIntegers, hxv, ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  obtain ⟨y, hy⟩ : ∃ y : v.adicCompletionIntegers K,
      ψ (finiteAdditiveInclusion K v (x * y)) ≠ 1 := by
    by_contra h
    simp only [not_exists, ne_eq, not_not] at h
    exact hx ((hψ.2.2.2 v hvS x).mp h)
  obtain ⟨s, hs⟩ := exists_integer_approx {v}
    (Pi.single v (-(y : FiniteCompletion K v)))
    (fun w hw => by
      rw [Finset.mem_singleton.mp hw, Pi.single_eq_same, Valuation.map_neg]
      exact y.property)
    (fun _ => -1) (fun _ _ => by omega)
  have hs' := hs v (Finset.mem_singleton_self v)
  rw [Pi.single_eq_same, sub_neg_eq_add] at hs'
  set e := algebraMap K (FiniteCompletion K v) (algebraMap (𝓞 K) K s) +
    (y : FiniteCompletion K v) with hedef
  have hxe : x * e ∈ v.adicCompletionIntegers K := by
    rw [mem_adicCompletionIntegers, map_mul, hxv]
    calc WithZero.exp 1 * Valued.v e ≤ WithZero.exp 1 * WithZero.exp (-1) :=
          mul_le_mul' le_rfl hs'
      _ = 1 := by rw [← WithZero.exp_add]; simp
  have h1 : ψ (finiteAdditiveInclusion K v (x * e)) = 1 := by
    simpa only [OneMemClass.coe_one, mul_one] using ((hψ.2.2.2 v hvS _).mpr hxe) 1
  refine ⟨s, fun h => hy ?_⟩
  have hsplit : x * (y : FiniteCompletion K v) =
      algebraMap K (FiniteCompletion K v) (-(z * algebraMap (𝓞 K) K s)) + x * e := by
    rw [hedef, hxdef, map_neg, map_mul]
    ring
  rw [hsplit, map_add, AddChar.map_add_eq_mul, h1, mul_one]
  unfold phase at h
  exact Circle.ext (h.trans Circle.coe_one.symm)

/-- Case `k ≥ ℓ + 2`: the local sum at `v` vanishes. -/
theorem unitSum_prime_eq_zero_of_large (ε : rootsOfUnity n K →* ℂˣ)
    {ψ : AddChar (Adeles K) Circle} (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (hvS : v ∉ S)
    (htame : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) (X : K) (π c₀ : Kˣ)
    (hπS : (π : K) ∈ R[S])
    (hπ : v.valuation K (π : K) = WithZero.exp (-1)) (hc₀ : v.valuation K (c₀ : K) = 1)
    {ℓ k : ℕ} (hX : v.valuation K X = WithZero.exp (-(ℓ : ℤ))) (hk : ℓ + 2 ≤ k) :
    unitSum S v hvS k (localTermFun hζ ε ψ X (π ^ k * c₀) v) = 0 := by
  have hk1 : 1 ≤ k := by omega
  have hX1 : v.valuation K X ≤ 1 := by
    rw [hX, ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  set c : Kˣ := π ^ k * c₀ with hcdef
  have hvc : v.valuation K (c : K) = WithZero.exp (-(k : ℤ)) := valuation_pow_mul hπ hc₀ k
  have hLC := localTermFun_isLocallyConstantAt hζ ε hψ X c hvS htame hk1
    (by rw [hvc]; exact mul_le_of_le_one_left' hX1)
  have hπ0 : (π : K) ≠ 0 := π.ne_zero
  have hc₀0 : (c₀ : K) ≠ 0 := c₀.ne_zero
  -- the additive witness
  set z : K := X / ((π : K) ^ (ℓ + 1) * c₀) with hzdef
  have hz : v.valuation K z = WithZero.exp 1 := by
    rw [hzdef, map_div₀, map_mul, map_pow, hπ, hc₀, mul_one, hX, ← WithZero.exp_nsmul,
      ← WithZero.exp_sub]
    congr 1
    simp
  obtain ⟨s, hs⟩ := exists_phase_ne_one hψ hvS hz
  let sS : R[S] := algebraMap (𝓞 K) R[S] s
  let πS : R[S] := ⟨π, hπS⟩
  let t : R[S] := πS ^ (k - ℓ - 1) * sS
  have htK : (t : K) = (π : K) ^ (k - ℓ - 1) * algebraMap (𝓞 K) K s := rfl
  have ht : v.valuation K (t : K) < 1 := by
    rw [htK, map_mul, map_pow, hπ]
    refine (mul_le_of_le_one_right' ?_).trans_lt ?_
    · exact valuation_of_algebraMap (K := K) v s ▸ v.intValuation_le_one s
    · rw [← WithZero.exp_nsmul, WithZero.exp_lt_one_iff]
      simp only [smul_neg, nsmul_eq_mul, mul_one, neg_lt_zero, Nat.cast_pos]
      omega
  have hphase : phase ψ v (X * (t : K) / (c : K)) ≠ 1 := by
    convert hs using 2
    rw [htK, hzdef, hcdef, Units.val_mul, Units.val_pow_eq_pow_val]
    have hpow : (π : K) ^ k = (π : K) ^ (k - ℓ - 1) * (π : K) ^ (ℓ + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    field_simp
  refine unitSum_eq_zero_of_mul S v hvS k (z := phase ψ v (X * (t : K) / (c : K))) hphase ?_
  conv_lhs => rw [← unitSum_comp_add hk1 ht hLC]
  rw [← unitSum_mul_left]
  refine unitSum_congr hk1 fun d hd => ?_
  have hdt : v.valuation K (d + t) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [hd]; exact ht), hd]
  rw [localTermFun_of_ne_zero hζ ε ψ X c v (ne_zero_of_valuation_eq_one hdt),
    localTermFun_of_ne_zero hζ ε ψ X c v (ne_zero_of_valuation_eq_one hd),
    localPairing_eq_of_sub_lt hζ v htame c (e := Units.mk0 d (ne_zero_of_valuation_eq_one hd))
      (by rw [Units.val_mk0]; exact hd)
      (by rw [Units.val_mk0, Units.val_mk0, add_sub_cancel_left]; exact ht),
    show X * (d + t) / c = X * d / c + X * t / c by ring, phase_add]
  ring

/-- Case `k = ℓ + 1`: reduction to level one and the substitution `d ↦ c₀ d`. -/
theorem unitSum_prime_critical (ε : rootsOfUnity n K →* ℂˣ) {ψ : AddChar (Adeles K) Circle}
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (hvS : v ∉ S)
    (htame : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) (X : K) (π c₀ : Kˣ)
    (hπ : v.valuation K (π : K) = WithZero.exp (-1)) (hc₀ : v.valuation K (c₀ : K) = 1)
    {ℓ : ℕ} (hX : v.valuation K X = WithZero.exp (-(ℓ : ℤ))) :
    unitSum S v hvS (ℓ + 1) (localTermFun hζ ε ψ X (π ^ (ℓ + 1) * c₀) v) =
      ((Ideal.absNorm v.asIdeal ^ ℓ : ℕ) : ℂ) *
        (((ε (localPairing hζ v π c₀) : ℂˣ) : ℂ) ^ (ℓ + 1) *
          unitSum S v hvS 1 (localTermFun hζ (ε ^ (ℓ + 1)) ψ (X / (π : K) ^ ℓ) π v)) := by
  have hπ0 : (π : K) ≠ 0 := π.ne_zero
  have hc₀0 : (c₀ : K) ≠ 0 := c₀.ne_zero
  have hvc := valuation_pow_mul hπ hc₀ (ℓ + 1)
  have hXc : v.valuation K X * WithZero.exp (-((1 : ℕ) : ℤ)) ≤
      v.valuation K ((π ^ (ℓ + 1) * c₀ : Kˣ) : K) := by
    rw [hvc, hX, ← WithZero.exp_add]
    apply le_of_eq
    congr 1
    push_cast
    ring
  have hLC := localTermFun_isLocallyConstantAt hζ ε hψ X (π ^ (ℓ + 1) * c₀) hvS htame le_rfl hXc
  rw [unitSum_of_locallyConstant_le le_rfl (by omega) hLC, Nat.add_sub_cancel,
    unitSum_localTermFun_twist hζ ε hψ X _ hvS htame hc₀ le_rfl hXc,
    mul_comm (π ^ (ℓ + 1)) c₀,
    unitSum_localTermFun_mul_modulus hζ ε ψ _ _ hvS htame hc₀ le_rfl,
    mul_div_cancel_right₀ _ hc₀0, localPairing_mul_left,
    localPairing_of_valuation_eq_one hζ v htame hc₀ hc₀, one_mul, localPairing_pow_left,
    map_pow, Units.val_pow_eq_pow_val]
  congr 2
  refine unitSum_congr le_rfl fun d hd => ?_
  have hd0 := ne_zero_of_valuation_eq_one hd
  rw [localTermFun_of_ne_zero hζ ε ψ X _ v hd0, localTermFun_of_ne_zero hζ _ ψ _ π v hd0,
    localPairing_pow_left, map_pow, MonoidHom.pow_apply]
  congr 2
  rw [Units.val_pow_eq_pow_val]
  field_simp
  ring

end Prime

end Langlands.KazhdanPatterson.KPRankTwoGaussPrime
