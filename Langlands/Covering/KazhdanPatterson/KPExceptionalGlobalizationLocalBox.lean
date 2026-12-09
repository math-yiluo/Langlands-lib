import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationRootPowerCoroot

/-! # Bruhat sections over boxes of the local diagonal torus -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter NumberField Langlands.Global KTheory IsDedekindDomain
open Langlands.ClassFieldTheory.Local (discreteLocalValuation)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}

local notation "V" => NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "dU" => GeneralLinear.Iwasawa.diagonalUnits

/-- A unit of a field whose `m`-th power lies in a valuation subring lies in it. -/
theorem valuationSubring_mem_of_pow_mem {L : Type*} [Field L] (A : ValuationSubring L) {m : ℕ}
    (hm : m ≠ 0) (a : Lˣ) (ha : ((a ^ m : Lˣ) : L) ∈ A) : (a : L) ∈ A := by
  rcases A.mem_or_inv_mem (a : L) with h | h
  · exact h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have he : a = a ^ (k + 1) * a⁻¹ ^ k := by group
    rw [he, Units.val_mul, Units.val_pow_eq_pow_val (a⁻¹)]
    refine mul_mem ha (pow_mem ?_ k)
    simpa only [Units.val_inv_eq_inv_val] using h

omit [NeZero n] in
/-- At a tame place, a unit whose `m`-th power is an integral unit is an integral unit. -/
theorem mem_units_kpNumberFieldIntegralRings_of_pow_mem {v : V}
    (hv : v ∈ kpNumberFieldTamePlaces (K := K) n) {m : ℕ} (hm : m ≠ 0) (a : (F v)ˣ)
    (ha : a ^ m ∈ (O v).toSubmonoid.units) : a ∈ (O v).toSubmonoid.units := by
  rcases v with v | w
  · let A := (discreteLocalValuation (HeightOneSpectrum.adicAbv K v).Completion).valuationSubring
    have h1 : ((a ^ m : (F (.inl v))ˣ) : F (.inl v)) ∈ A := ha.1
    have h2 : ((a⁻¹ ^ m : (F (.inl v))ˣ) : F (.inl v)) ∈ A := by
      rw [inv_pow]
      exact ha.2
    exact ⟨valuationSubring_mem_of_pow_mem A hm a h1, valuationSubring_mem_of_pow_mem A hm a⁻¹ h2⟩
  · exact False.elim hv

private theorem mem_finitePlaceUnits_of_integral_unit (v : HeightOneSpectrum (𝓞 K))
    (x : (HeightOneSpectrum.adicAbv K v).Completionˣ)
    (hx : x ∈ (O (.inl v)).toSubmonoid.units) : x ∈ finitePlaceUnits v := by
  let d := discreteLocalValuation (HeightOneSpectrum.adicAbv K v).Completion
  have h₁ : d (x : (HeightOneSpectrum.adicAbv K v).Completion) ≤ 1 := hx.1
  have h₂ : d ((x⁻¹ : (HeightOneSpectrum.adicAbv K v).Completionˣ) :
      (HeightOneSpectrum.adicAbv K v).Completion) ≤ 1 := hx.2
  rw [Units.val_inv_eq_inv_val, map_inv₀] at h₂
  have hpos : 0 < d (x : (HeightOneSpectrum.adicAbv K v).Completion) :=
    pos_iff_ne_zero.mpr ((map_ne_zero d).mpr x.ne_zero)
  exact (Valuation.mem_unitGroup_iff (HeightOneSpectrum.adicAbv K v).Completion d x).mpr
    (le_antisymm h₁ ((inv_le_one₀ hpos).mp h₂))

private theorem degree_ne_zero (v : V) : (n : F v) ≠ 0 := by
  intro h
  have hn : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  apply hn
  apply (algebraMap K (F v)).injective
  rw [map_natCast, map_zero, h]

/-- A diagonal matrix with integral unit entries lies in the integral linear group. -/
theorem diagonalUnits_mem_integralSubgroup {v : V} {β : Fin r → (F v)ˣ}
    (hβ : ∀ k, β k ∈ (O v).toSubmonoid.units) :
    dU β ∈ GeneralLinearGroup.integralSubgroup (Fin r) (O v) := by
  rw [GeneralLinearGroup.mem_integralSubgroup]
  constructor
  · intro i j
    change Matrix.diagonal (fun k => (β k : F v)) i j ∈ O v
    rw [Matrix.diagonal_apply]
    split_ifs with h
    · exact (hβ i).1
    · exact zero_mem _
  · intro i j
    change Matrix.diagonal (fun k => (((β k)⁻¹ : (F v)ˣ) : F v)) i j ∈ O v
    rw [Matrix.diagonal_apply]
    split_ifs with h
    · exact (hβ i).2
    · exact zero_mem _

namespace WeilHilbertSymbol

variable (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ v : NumberFieldPlace K, (typeASteinbergProjection r (KTheory.placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup r (KTheory.placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection r (KTheory.placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (KTheory.placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : NumberFieldPlace K) (α : TypeARoot (r + 1)) (a b : (KTheory.placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)

local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "Q" => kpNumberFieldLocalBruhatCocycle hζ c hc ρ
local notation "e" => kpNumberFieldLocalBruhatEquiv hζ c hc ρ hJ s hs

omit [NumberField K] [NeZero n] in
private theorem coefficient_pow (a : rootsOfUnity n K) : a ^ n = 1 :=
  Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)

private theorem placePairing_skew (v : V) (a b : (F v)ˣ) :
    (kpNumberFieldPlacePairing hζ v)⁻¹ a b * (kpNumberFieldPlacePairing hζ v)⁻¹ b a = 1 := by
  change (kpNumberFieldPlacePairing hζ v a b)⁻¹ * (kpNumberFieldPlacePairing hζ v b a)⁻¹ = 1
  rw [kpNumberFieldPlacePairing_swap hζ v a b, inv_inv, inv_mul_cancel]

/-- The torus pairing of the place pairing vanishes on a subgroup of diagonal tuples. -/
def IsKPPlacePairingTrivial (v : V) (B : Subgroup (Fin r → (F v)ˣ)) : Prop :=
  ∀ τ ∈ B, ∀ τ' ∈ B, torusPairing (kpNumberFieldPlacePairing hζ v) c τ τ' = 1

/-- The torus pairing vanishes when its first argument is an `n`-th power. -/
theorem torusPairing_kpNumberFieldPlacePairing_pow_left (v : V) (β τ : Fin r → (F v)ˣ) :
    torusPairing (kpNumberFieldPlacePairing hζ v) c (β ^ n) τ = 1 := by
  rw [map_pow, MonoidHom.pow_apply, coefficient_pow]

/-- The torus pairing vanishes on the `n`-th powers. -/
theorem isKPPlacePairingTrivial_range_pow (v : V) :
    IsKPPlacePairingTrivial hζ c v (powMonoidHom n : (Fin r → (F v)ˣ) →* _).range := by
  rintro _ ⟨β, rfl⟩ τ' _
  exact torusPairing_kpNumberFieldPlacePairing_pow_left hζ c v β τ'

/-- At a tame place the torus pairing vanishes on integral unit tuples. -/
theorem torusPairing_kpNumberFieldPlacePairing_units {v : V}
    (hv : v ∈ kpNumberFieldTamePlaces (K := K) n) {τ τ' : Fin r → (F v)ˣ}
    (hτ : ∀ k, τ k ∈ (O v).toSubmonoid.units) (hτ' : ∀ k, τ' k ∈ (O v).toSubmonoid.units) :
    torusPairing (kpNumberFieldPlacePairing hζ v) c τ τ' = 1 := by
  have hH (a : (F v)ˣ) (ha : a ∈ (O v).toSubmonoid.units) (b : (F v)ˣ)
      (hb : b ∈ (O v).toSubmonoid.units) : kpNumberFieldPlacePairing hζ v a b = 1 := by
    rw [kpNumberFieldPlacePairing_apply]
    rcases v with v | w
    · exact finitePlaceSteinbergSymbol_units v hζ hv
        (mem_finitePlaceUnits_of_integral_unit v b hb) (mem_finitePlaceUnits_of_integral_unit v a ha)
    · exact False.elim hv
  rw [torusPairing_apply, Finset.prod_eq_one (fun ij _ => hH _ (hτ ij.1) _ (hτ' ij.2)),
    hH _ (Subgroup.prod_mem _ fun i _ => hτ i) _ (Subgroup.prod_mem _ fun i _ => hτ' i), one_zpow,
    one_mul]

variable {hζ c}

include hcoeff in
/-- The Bruhat section over a box of diagonal tuples on which the torus pairing vanishes. -/
def kpLocalBoxSection (v : V) (B : Subgroup (Fin r → (F v)ˣ))
    (hB : IsKPPlacePairingTrivial hζ c v B) : B →* (Q v).Extension where
  toFun τ := sectionMap (Q v) (dU τ.val)
  map_one' := by
    apply NormalizedTwoCocycle.Extension.ext
    · rfl
    · exact map_one dU
  map_mul' τ τ' := by
    change sectionMap (Q v) (dU (τ.val * τ'.val)) = _
    rw [NormalizedTwoCocycle.Extension.sectionMap_mul, kpNumberFieldLocalBruhatCocycle_diagonal hζ c hc ρ hcoeff v,
      hB _ τ.2 _ τ'.2, map_one, one_mul, map_mul]

/-- The elements of the local cover whose normalized Bruhat coordinates are the Bruhat section
over a box `B`. -/
def kpLocalBoxSubgroup (v : V) (B : Subgroup (Fin r → (F v)ˣ))
    (hB : IsKPPlacePairingTrivial hζ c v B) : Subgroup ((D₀).localCocycle v).Extension :=
  (kpLocalBoxSection hc ρ hcoeff v B hB).range.comap (e v).toMonoidHom

theorem mem_kpLocalBoxSubgroup_iff (v : V) (B : Subgroup (Fin r → (F v)ˣ))
    (hB : IsKPPlacePairingTrivial hζ c v B) (x : ((D₀).localCocycle v).Extension) :
    x ∈ kpLocalBoxSubgroup hc ρ hJ s hs hcoeff v B hB ↔
      (e v x).left = 1 ∧ ∃ τ ∈ B, x.right = dU τ := by
  constructor
  · rintro ⟨τ, hτ⟩
    have hl : (e v x).left = 1 := by
      rw [← show kpLocalBoxSection hc ρ hcoeff v B hB τ = e v x from hτ]
      rfl
    have hr : (e v x).right = dU τ.val := by
      rw [← show kpLocalBoxSection hc ρ hcoeff v B hB τ = e v x from hτ]
      rfl
    refine ⟨hl, τ.val, τ.2, ?_⟩
    rw [← hr, kpNumberFieldLocalBruhatEquiv_right]
  · rintro ⟨hl, τ, hτ, hx⟩
    refine ⟨⟨τ, hτ⟩, ?_⟩
    change sectionMap (Q v) (dU τ) = e v x
    rw [← NormalizedTwoCocycle.Extension.inl_mul_sectionMap (Q v) (e v x), hl, map_one, one_mul,
      kpNumberFieldLocalBruhatEquiv_right, hx]

/-- An element of a box subgroup over the identity is trivial. -/
theorem eq_one_of_mem_kpLocalBoxSubgroup {v : V} {B : Subgroup (Fin r → (F v)ˣ)}
    {hB : IsKPPlacePairingTrivial hζ c v B} {x : ((D₀).localCocycle v).Extension}
    (hx : x ∈ kpLocalBoxSubgroup hc ρ hJ s hs hcoeff v B hB) (h1 : x.right = 1) : x = 1 := by
  have hl := ((mem_kpLocalBoxSubgroup_iff hc ρ hJ s hs hcoeff v B hB x).mp hx).1
  apply (e v).injective
  rw [map_one]
  apply NormalizedTwoCocycle.Extension.ext hl
  rw [kpNumberFieldLocalBruhatEquiv_right, h1]
  rfl

/-- Changing the box: an element of one box subgroup lying over a tuple of a second box lies in
the second box subgroup. -/
theorem mem_kpLocalBoxSubgroup_of_mem {v : V} {B B' : Subgroup (Fin r → (F v)ˣ)}
    {hB : IsKPPlacePairingTrivial hζ c v B} (hB' : IsKPPlacePairingTrivial hζ c v B')
    {x : ((D₀).localCocycle v).Extension} (hx : x ∈ kpLocalBoxSubgroup hc ρ hJ s hs hcoeff v B hB)
    {τ : Fin r → (F v)ˣ} (hτ : τ ∈ B') (hxτ : x.right = dU τ) :
    x ∈ kpLocalBoxSubgroup hc ρ hJ s hs hcoeff v B' hB' :=
  (mem_kpLocalBoxSubgroup_iff hc ρ hJ s hs hcoeff v B' hB' x).mpr
    ⟨((mem_kpLocalBoxSubgroup_iff hc ρ hJ s hs hcoeff v B hB x).mp hx).1, τ, hτ, hxτ⟩

/-- **Power principle.** The `n`-th power of an element over a diagonal tuple `θ` whose
self-pairing is killed by `n choose 2` lies in every box subgroup containing `θ ^ n`. -/
theorem pow_mem_kpLocalBoxSubgroup {v : V} {B : Subgroup (Fin r → (F v)ˣ)}
    (hB : IsKPPlacePairingTrivial hζ c v B) {x : ((D₀).localCocycle v).Extension}
    {θ : Fin r → (F v)ˣ} (hx : x.right = dU θ)
    (hθ : torusPairing (kpNumberFieldPlacePairing hζ v) c θ θ ^ n.choose 2 = 1)
    (hθB : θ ^ n ∈ B) : x ^ n ∈ kpLocalBoxSubgroup hc ρ hJ s hs hcoeff v B hB := by
  refine ⟨⟨θ ^ n, hθB⟩, ?_⟩
  change sectionMap (Q v) (dU (θ ^ n)) = e v (x ^ n)
  have hex : (e v x).right = dU θ := by
    rw [kpNumberFieldLocalBruhatEquiv_right, hx]
  rw [show e v (x ^ n) = e v x ^ n from map_pow _ _ _, kpDiagonalCover_pow (Q v) dU (kpNumberFieldPlacePairing hζ v) c
    (kpNumberFieldLocalBruhatCocycle_diagonal hζ c hc ρ hcoeff v) hex n, coefficient_pow, hθ,
    mul_one, map_one, one_mul]

/-- The canonical coroot word at an `n`-th power lies in the box subgroup of `n`-th powers. -/
theorem kpLocalCorootLift_pow_mem_kpLocalBoxSubgroup (v : V) {i j : Fin r} (hij : i ≠ j)
    (a : (F v)ˣ) :
    kpLocalCorootLift ((D₀).localCocycle v) n hij (a ^ n) ∈
      kpLocalBoxSubgroup hc ρ hJ s hs hcoeff v (powMonoidHom n).range
        (isKPPlacePairingTrivial_range_pow hζ c v) := by
  refine ⟨⟨kpRootDiagonal i j a ^ n, kpRootDiagonal i j a, rfl⟩, ?_⟩
  exact (kpLevelNormalizedBruhatEquiv_powerCoroot (hc v) (ρ v) (s v) (degree_ne_zero v)
    coefficient_pow (kpNumberFieldPlacePairing hζ v) c (hcoeff v) (placePairing_skew hζ v)
    hij a).symm

include hcoeff in
/-- At a tame place, an element over the `n`-th power of a tuple of integral units whose
normalized Bruhat coordinate has trivial coefficient lies in the lifted level. -/
theorem mem_liftedLevel_of_left_eq_one {v : V} (hv : v ∈ kpNumberFieldTamePlaces (K := K) n)
    {x : ((D₀).localCocycle v).Extension} (hl : (e v x).left = 1) {β : Fin r → (F v)ˣ}
    (hβ : ∀ k, β k ∈ (O v).toSubmonoid.units) (hx : x.right = dU (β ^ n)) :
    x ∈ (D₀).liftedLevel v := by
  let B : Subgroup (Fin r → (F v)ˣ) := Subgroup.pi Set.univ fun _ => (O v).toSubmonoid.units
  have hB : IsKPPlacePairingTrivial hζ c v B := fun τ hτ τ' hτ' =>
    torusPairing_kpNumberFieldPlacePairing_units hζ c hv (fun k => hτ k (Set.mem_univ k))
      (fun k => hτ' k (Set.mem_univ k))
  have hlev : dU β ∈ adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r v := by
    simpa [adelicTameLinearLevel, hv] using diagonalUnits_mem_integralSubgroup hβ
  let y := (D₀).levelLift v ⟨dU β, hlev⟩
  have hy : y.right = dU β := rfl
  have hβn : β ^ n ∈ B := fun k _ => pow_mem (hβ k) n
  have hyn := pow_mem_kpLocalBoxSubgroup hc ρ hJ s hs hcoeff hB hy
    (by rw [torusPairing_kpNumberFieldPlacePairing_units hζ c hv hβ hβ, one_pow]) hβn
  have hxB : x ∈ kpLocalBoxSubgroup hc ρ hJ s hs hcoeff v B hB :=
    (mem_kpLocalBoxSubgroup_iff hc ρ hJ s hs hcoeff v B hB x).mpr ⟨hl, β ^ n, hβn, hx⟩
  have hyr : (y ^ n).right = dU (β ^ n) := by
    rw [map_pow]
    exact (map_pow (NormalizedTwoCocycle.Extension.projection ((D₀).localCocycle v)) y n).trans
      (congrArg (· ^ n) hy)
  have h1 := eq_one_of_mem_kpLocalBoxSubgroup hc ρ hJ s hs hcoeff
    (Subgroup.mul_mem _ hxB (Subgroup.inv_mem _ hyn))
    (by rw [NormalizedTwoCocycle.Extension.mul_right, NormalizedTwoCocycle.Extension.inv_right,
      hx, hyr, mul_inv_cancel])
  rw [mul_inv_eq_one.mp h1]
  exact pow_mem (show y ∈ (D₀).liftedLevel v from ⟨_, rfl⟩) n

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
