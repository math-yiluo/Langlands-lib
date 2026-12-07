import Langlands.Covering.KazhdanPatterson.KPRootPowerHeckeExistence
import Langlands.Covering.KazhdanPatterson.KPExceptionalRootCharacters
import Langlands.KTheory.MilnorK2Laws

/-!
# The root characters at an exceptional point of the Kazhdan–Patterson cover

On the cover of `GL_r(𝔸_K)` built from the Hilbert symbol of Kazhdan and Patterson, the
root-power elements `m^n [m, m']^{n(n-1)/2}` of the roots `(i, k)` and `(k, j)` multiply to that of
`(i, j)` (`kpWeil_kpRootPowerLift_mul_root`). Hence the root character of `(i, j)`, `i < j`, of an
exceptional quasicharacter is the `(j - i)`-th power of the idele norm
(`kpWeil_onIdeles_eq_full_pow`).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Covering.GenuineAutomorphic NumberField KTheory
open NormalizedTwoCocycle.Extension (projection)
open scoped NNReal commutatorElement

attribute [local instance] trivialCoefficientAction

universe u w

section TorusPairing

variable {U B : Type*} [CommGroup U] [CommGroup B] {r : ℕ}

theorem diagonalDeterminant_kpCorootTuple (i j : Fin r) (x : U) :
    diagonalDeterminant (kpCorootTuple i j x) = 1 := by
  rw [diagonalDeterminant_apply, kpCorootTuple_apply]
  simp only [Pi.mul_apply]
  rw [Finset.prod_mul_distrib, Fintype.prod_pi_mulSingle', Fintype.prod_pi_mulSingle',
    mul_inv_cancel]

/-- The coroot tuple of `(k, j)` commutes, in the torus pairing, with a tuple supported at a
third index `i`. -/
theorem torusCommutatorPairing_kpCorootTuple_mulSingle_of_ne (H : U →* U →* B)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (c : ℤ) {i k j : Fin r} (hik : i ≠ k) (hij : i ≠ j)
    (x a : U) :
    torusCommutatorPairing H c (kpCorootTuple k j x) (Pi.mulSingle i a) = 1 := by
  rw [torusCommutatorPairing_mulSingle H hskew, diagonalDeterminant_kpCorootTuple,
    kpCorootTuple_apply, Pi.mul_apply, Pi.mulSingle_eq_of_ne hik, Pi.mulSingle_eq_of_ne hij]
  simp

/-- The torus pairing of `α_{ik}^∨(x^N) e_k(u^N)⁻¹` with `α_{kj}^∨(x)` is trivial when
`H(u, x) H(x, x) = 1`. -/
theorem torusCommutatorPairing_rootPower_aux (H : U →* U →* B)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (c : ℤ) {i k j : Fin r} (hik : i ≠ k) (hkj : k ≠ j)
    (hij : i ≠ j) (x u : U) (N : ℕ) (hux : H u x * H x x = 1) :
    torusCommutatorPairing H c (kpCorootTuple i k (x ^ N) * (Pi.mulSingle k (u ^ N))⁻¹)
      (kpCorootTuple k j x) = 1 := by
  set t := kpCorootTuple i k (x ^ N) * (Pi.mulSingle k (u ^ N))⁻¹ with ht
  have hdet : diagonalDeterminant t = (u ^ N)⁻¹ := by
    rw [ht, map_mul, map_inv, diagonalDeterminant_kpCorootTuple, diagonalDeterminant_apply,
      Fintype.prod_pi_mulSingle', one_mul]
  have htk : t k = (x ^ N)⁻¹ * (u ^ N)⁻¹ := by
    rw [ht, Pi.mul_apply, Pi.inv_apply, kpCorootTuple_apply, Pi.mul_apply,
      Pi.mulSingle_eq_of_ne hik.symm, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same, one_mul]
  have htj : t j = 1 := by
    simp [ht, kpCorootTuple_apply, Pi.mulSingle_eq_of_ne hij.symm, Pi.mulSingle_eq_of_ne hkj.symm]
  rw [kpCorootTuple_apply, map_mul, torusCommutatorPairing_mulSingle H hskew,
    torusCommutatorPairing_mulSingle H hskew, hdet, htk, htj]
  have hb : H x x = (H u x)⁻¹ := eq_inv_of_mul_eq_one_right hux
  simp only [map_mul, map_inv, map_div, map_zpow, map_pow, MonoidHom.mul_apply,
    MonoidHom.inv_apply, MonoidHom.div_apply, MonoidHom.zpow_apply, MonoidHom.pow_apply, hb,
    div_one]
  rw [inv_pow, inv_inv, mul_inv_cancel, div_one, mul_inv_cancel]

end TorusPairing

section Cover

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)

/-- A root character is the composition of `ω` with the root-power elements
`kpRootPowerElement`. -/
theorem IsKPRootPowerHeckeCharacter.onIdeles_eq {ω : kpPowerCenterPreimage D c →* ℂˣ} {i j : Fin r}
    {χ : HeckeCharacter K} (hχ : IsKPRootPowerHeckeCharacter D c ω i j χ)
    (hA : ∀ a : A, a ^ n = 1) (x : Ideles K) :
    χ.onIdeles x = ω (kpRootPowerElement D c hA i j x) := by
  obtain ⟨m, hm⟩ := kpNumberFieldAdelicProjection_surjective D (kpCorootMatrix i j x)
  obtain ⟨m', hm'⟩ := kpNumberFieldAdelicProjection_surjective D (kpSignMatrix K i)
  have hY := rootPower_mem_kpPowerCenterPreimage D c i j x m m' hm hm'
  rw [hχ x m m' hm hm' hY]
  refine congrArg ω (Subtype.ext ?_)
  change _ = kpRootPowerLift D (kpSignMatrix K i) (kpCorootMatrix i j x)
  rw [← hm, ← hm', kpRootPowerLift_eq D hA]
  rfl

/-- At an exceptional quasicharacter, `ω` takes the root-power element of a simple root
`(i, i + 1)` at `x` to the idele norm of `x`. -/
theorem IsKPAdelicExceptionalCharacter.rootPowerElement_simple {ω : kpPowerCenterPreimage D c →* ℂˣ}
    (hω : IsKPAdelicExceptionalCharacter D c ω) (hA : ∀ a : A, a ^ n = 1) {i j : Fin r}
    (hij : j.val = i.val + 1) (x : Ideles K) :
    ((ω (kpRootPowerElement D c hA i j x) : ℂˣ) : ℂ) =
      (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) := by
  obtain ⟨m, hm⟩ := kpNumberFieldAdelicProjection_surjective D (kpCorootMatrix i j x)
  obtain ⟨m', hm'⟩ := kpNumberFieldAdelicProjection_surjective D (kpSignMatrix K i)
  have hY := rootPower_mem_kpPowerCenterPreimage D c i j x m m' hm hm'
  rw [← hω i j hij x m m' hm hm' hY]
  refine congrArg (fun z => ((ω z : ℂˣ) : ℂ)) (Subtype.ext ?_)
  change kpRootPowerLift D (kpSignMatrix K i) (kpCorootMatrix i j x) = _
  rw [← hm, ← hm', kpRootPowerLift_eq D hA]
  rfl

end Cover

section WeilHilbert

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K,
    J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1))
    (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) =
      (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)

local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

/-- The place components of the idele `-1`. -/
theorem idelePlaceComponent_equivAdeleRingUnits_symm_neg_one (v : NumberFieldPlace K) :
    idelePlaceComponent v ((_root_.IdeleGroup.equivAdeleRingUnits (K := K)).symm (-1)) = -1 := by
  apply Units.ext
  have h : ∀ a : _root_.IdeleGroup K, (idelePlaceComponent v a : placeCompletion K v) =
      kpNumberFieldAdeleEquiv.symm (_root_.IdeleGroup.equivAdeleRingUnits a).val v := by
    intro a
    cases v <;> rfl
  rw [h, MulEquiv.apply_symm_apply]
  simp

omit [NeZero n] in
/-- The Steinberg relation `(-x, x) = 1` for the idelic Hilbert pairing, with `-x` written as the
product of `x` with the idele `-1`. -/
theorem ideleHilbertPairing_neg_one_mul_self [NeZero n] (x : _root_.IdeleGroup K) :
    ideleHilbertPairing hζ ((_root_.IdeleGroup.equivAdeleRingUnits (K := K)).symm (-1) * x) x =
      1 := by
  rw [ideleHilbertPairing_apply]
  refine finprod_eq_one_of_forall_eq_one fun v => ?_
  rw [ideleHilbertFactor, map_mul, idelePlaceComponent_equivAdeleRingUnits_symm_neg_one, neg_one_mul,
    (placeSteinbergSymbol hζ v).swap, SteinbergSymbol.neg_self, inv_one]

include hcoeff in
/-- On the cover built from the Hilbert symbol of Kazhdan and Patterson, the root-power element of
`(i, j)` is the product of those of `(i, k)` and `(k, j)`, for distinct `i`, `k`, `j`. -/
theorem kpWeil_kpRootPowerLift_mul_root {i k j : Fin r} (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j)
    (x : Ideles K) :
    kpRootPowerLift D₀ (kpSignMatrix K i) (kpCorootMatrix i j x) =
      kpRootPowerLift D₀ (kpSignMatrix K i) (kpCorootMatrix i k x) *
        kpRootPowerLift D₀ (kpSignMatrix K k) (kpCorootMatrix k j x) := by
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := fun a =>
    Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  set N := n * (n - 1) / 2 with hN
  obtain ⟨m₁, h₁⟩ := kpNumberFieldAdelicProjection_surjective D₀ (kpCorootMatrix i k x)
  obtain ⟨m₂, h₂⟩ := kpNumberFieldAdelicProjection_surjective D₀ (kpCorootMatrix k j x)
  obtain ⟨a, ha⟩ := kpNumberFieldAdelicProjection_surjective D₀ (kpSignMatrix K i)
  obtain ⟨b, hb⟩ := kpNumberFieldAdelicProjection_surjective D₀ (kpSignMatrix K k)
  have h₁₂ : kpNumberFieldAdelicProjection D₀ (m₁ * m₂) = kpCorootMatrix i j x := by
    rw [map_mul, h₁, h₂]
    change GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K) (kpCorootTuple i k x) *
        GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K) (kpCorootTuple k j x) =
      GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K) (kpCorootTuple i j x)
    rw [← map_mul]
    congr 1
    rw [kpCorootTuple_apply, kpCorootTuple_apply, kpCorootTuple_apply, mul_assoc]
    congr 1
    rw [← mul_assoc, ← Pi.mulSingle_mul, inv_mul_cancel, Pi.mulSingle_one, one_mul]
  have hc₁₂ := commutatorElement_mem_center_of_diagonal D₀ h₁ h₂
  have hc₁a := commutatorElement_mem_center_of_diagonal D₀ h₁ ha
  have hc₂a := commutatorElement_mem_center_of_diagonal D₀ h₂ ha
  have hc₂b := commutatorElement_mem_center_of_diagonal D₀ h₂ hb
  have hcb₂ := commutatorElement_mem_center_of_diagonal D₀ hb h₂
  let e := _root_.IdeleGroup.equivAdeleRingUnits (K := K)
  set u := e.symm (-1) with hu
  have key : ∀ (i' j' : Fin r) (z : _root_.IdeleGroup K),
      kpIdelicDiagonal K r (kpCorootTuple i' j' z) = kpCorootMatrix i' j' (e z) := by
    intro i' j' z
    rw [kpIdelicDiagonal, MonoidHom.comp_apply, kpCorootMatrix, MonoidHom.comp_apply]
    congr 1
    exact kpCorootTuple_map e.toMonoidHom i' j' z
  have keyS : ∀ i' : Fin r, kpIdelicDiagonal K r (Pi.mulSingle i' u) = kpSignMatrix K i' := by
    intro i'
    rw [kpIdelicDiagonal, MonoidHom.comp_apply, kpSignMatrix]
    congr 1
    funext l
    change e ((Pi.mulSingle i' u : Fin r → _root_.IdeleGroup K) l) =
      (Pi.mulSingle i' (-1) : Fin r → (AdeleRing (𝓞 K) K)ˣ) l
    rw [Pi.apply_mulSingle (fun _ => ⇑e) (fun _ => map_one e) i' u l, hu,
      MulEquiv.apply_symm_apply]
  have hskew : ∀ a b : _root_.IdeleGroup K,
      (ideleHilbertPairing hζ)⁻¹ b a = ((ideleHilbertPairing hζ)⁻¹ a b)⁻¹ := fun a b => by
    simp only [MonoidHom.inv_apply, ideleHilbertPairing_swap hζ a b]
  have hux : ∀ y : _root_.IdeleGroup K,
      (ideleHilbertPairing hζ)⁻¹ u y * (ideleHilbertPairing hζ)⁻¹ y y = 1 := by
    intro y
    simp only [MonoidHom.inv_apply]
    rw [← mul_inv, ← MonoidHom.mul_apply, ← map_mul, ideleHilbertPairing_neg_one_mul_self hζ y,
      inv_one]
  -- `m₂` commutes with the lift `a` of `e_i(-1)`.
  have hm₂a : ⁅m₂, a⁆ = 1 := by
    rw [commutatorElement_eq_one_iff_commute]
    refine (kpIdelicDiagonal_commute_iff hζ c D₀ hc ρ s
      (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ) (ideleHilbertPairing hζ)⁻¹
      (Or.inr ⟨rfl, rfl⟩) (fun _ => rfl) hcoeff (t := kpCorootTuple k j (e.symm x))
      (w := Pi.mulSingle i u) ?_ ?_).mpr ?_
    · rw [key, MulEquiv.apply_symm_apply, h₂]
    · rw [keyS, ha]
    · exact torusCommutatorPairing_kpCorootTuple_mulSingle_of_ne _ hskew c hik hij _ _
  -- `m₁ ^ N (b ^ N)⁻¹` commutes with `m₂`.
  have hz : ⁅m₁ ^ N * (b ^ N)⁻¹, m₂⁆ = 1 := by
    rw [commutatorElement_eq_one_iff_commute]
    refine (kpIdelicDiagonal_commute_iff hζ c D₀ hc ρ s
      (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ) (ideleHilbertPairing hζ)⁻¹
      (Or.inr ⟨rfl, rfl⟩) (fun _ => rfl) hcoeff
      (t := kpCorootTuple i k (e.symm x ^ N) * (Pi.mulSingle k (u ^ N))⁻¹)
      (w := kpCorootTuple k j (e.symm x)) ?_ ?_).mpr ?_
    · rw [map_mul, map_inv, map_pow, map_pow, h₁, hb, map_mul, map_inv, map_pow,
        map_pow (kpIdelicDiagonal K r), key, MulEquiv.apply_symm_apply, Pi.mulSingle_pow,
        map_pow (kpIdelicDiagonal K r), keyS]
    · rw [key, MulEquiv.apply_symm_apply, h₂]
    · exact torusCommutatorPairing_rootPower_aux _ hskew c hik hkj hij _ _ N (hux _)
  -- The class-two identities.
  have hbN : ⁅b ^ N, m₂⁆ ∈ Subgroup.center (D₀).cocycle.Extension := by
    rw [commutatorElement_pow_left_of_mem_center hcb₂]
    exact Subgroup.pow_mem _ hcb₂ N
  have e3 : ⁅m₁ ^ N, m₂⁆ = ⁅b ^ N, m₂⁆ := by
    have h := commutatorElement_mul_left_of_mem_center (a := m₁ ^ N * (b ^ N)⁻¹) hbN
    rw [inv_mul_cancel_right, hz, one_mul] at h
    exact h
  have hkey : ⁅m₂, b⁆ ^ N = (⁅m₁, m₂⁆ ^ N)⁻¹ := by
    rw [← commutatorElement_pow_left_of_mem_center hc₁₂, e3,
      commutatorElement_pow_left_of_mem_center hcb₂, ← commutatorElement_inv, inv_pow]
  have hpow := mul_pow_mul_commutatorElement_pow_choose hc₁₂ n
  rw [Nat.choose_two_right, ← hN] at hpow
  have hpow' : (m₁ * m₂) ^ n = m₁ ^ n * m₂ ^ n * ⁅m₂, b⁆ ^ N := by
    rw [hkey]
    exact eq_mul_inv_of_mul_eq hpow
  have hcomm₁ : ⁅m₁ * m₂, a⁆ = ⁅m₁, a⁆ := by
    rw [commutatorElement_mul_left_of_mem_center hc₂a, hm₂a, mul_one]
  rw [← h₁₂, ← h₁, ← h₂, ← ha, ← hb, kpRootPowerLift_eq D₀ hA, kpRootPowerLift_eq D₀ hA,
    kpRootPowerLift_eq D₀ hA, ← hN, hcomm₁, hpow']
  have hW := Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hc₁a N)
  calc m₁ ^ n * m₂ ^ n * ⁅m₂, b⁆ ^ N * ⁅m₁, a⁆ ^ N
      = m₁ ^ n * ((m₂ ^ n * ⁅m₂, b⁆ ^ N) * ⁅m₁, a⁆ ^ N) := by simp only [mul_assoc]
    _ = m₁ ^ n * (⁅m₁, a⁆ ^ N * (m₂ ^ n * ⁅m₂, b⁆ ^ N)) := by rw [hW]
    _ = m₁ ^ n * ⁅m₁, a⁆ ^ N * (m₂ ^ n * ⁅m₂, b⁆ ^ N) := by simp only [mul_assoc]

include hcoeff in
/-- At an exceptional quasicharacter `ω` of the cover built from the Hilbert symbol of Kazhdan and
Patterson, `ω` takes the root-power element of `(i, j)`, `i < j`, at `x` to `‖x‖^{j-i}`. -/
theorem kpWeil_rootPowerElement_exceptional (ω : kpPowerCenterPreimage D₀ c →* ℂˣ)
    (hω : IsKPAdelicExceptionalCharacter D₀ c ω) (hA : ∀ a : rootsOfUnity n K, a ^ n = 1)
    {i j : Fin r} (hij : i < j) (x : Ideles K) :
    ((ω (kpRootPowerElement D₀ c hA i j x) : ℂˣ) : ℂ) =
      (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ (j.val - i.val) := by
  obtain ⟨d, hd⟩ : ∃ d, j.val = i.val + 1 + d := ⟨j.val - i.val - 1, by
    have : i.val < j.val := hij
    omega⟩
  induction d generalizing j with
  | zero =>
    rw [hω.rootPowerElement_simple D₀ c hA (by omega) x, show j.val - i.val = 1 by omega,
      pow_one]
  | succ d ih =>
    have hk : j.val - 1 < r := by omega
    let k : Fin r := ⟨j.val - 1, hk⟩
    have hik : i < k := by change i.val < j.val - 1; omega
    have hkj : k.val + 1 = j.val := by change j.val - 1 + 1 = j.val; omega
    have hmul : kpRootPowerElement D₀ c hA i j x =
        kpRootPowerElement D₀ c hA i k x * kpRootPowerElement D₀ c hA k j x :=
      Subtype.ext (kpWeil_kpRootPowerLift_mul_root hζ c hc ρ hJ s hs hcoeff hik.ne
        (Fin.ne_of_val_ne (by omega)) hij.ne x)
    rw [hmul, map_mul, Units.val_mul, ih hik (by change j.val - 1 = i.val + 1 + d; omega),
      hω.rootPowerElement_simple D₀ c hA hkj.symm x, ← pow_succ,
      show k.val - i.val + 1 = j.val - i.val by change j.val - 1 - i.val + 1 = j.val - i.val; omega]

include hcoeff in
/-- At an exceptional quasicharacter of the cover built from the Hilbert symbol of Kazhdan and
Patterson, the root character of `(i, j)`, `i < j`, is `‖·‖^{j-i}`. -/
theorem kpWeil_onIdeles_eq_full_pow (ω : kpPowerCenterPreimage D₀ c →* ℂˣ)
    (hω : IsKPAdelicExceptionalCharacter D₀ c ω) {i j : Fin r} (hij : i < j)
    {χ : HeckeCharacter K} (hχ : IsKPRootPowerHeckeCharacter D₀ c ω i j χ) (x : Ideles K) :
    ((χ.onIdeles x : ℂˣ) : ℂ) =
      (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ (j.val - i.val) := by
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := fun a =>
    Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  rw [hχ.onIdeles_eq D₀ c hA x]
  exact kpWeil_rootPowerElement_exceptional hζ c hc ρ hJ s hs hcoeff ω hω hA hij x

end WeilHilbert

end Langlands.KazhdanPatterson
