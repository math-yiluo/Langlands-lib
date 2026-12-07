import Langlands.Covering.KazhdanPatterson.KPAdelicLocalPower
import Langlands.Covering.KazhdanPatterson.KPTameTorusOrthogonality
import Langlands.Covering.KazhdanPatterson.KPTorusStoneVonNeumannCenter
import Langlands.Covering.KazhdanPatterson.CoverCenter
import Langlands.GroupTheory.MaximalCommutativeSubgroup

/-!
# Centralizers of lifted integral diagonal groups at tame places

At a tame place, an element of the covered torus that commutes with the lifted
integral diagonal group is a product of an element over the scalar-power
subgroup and an element of the lifted integral diagonal group.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField KTheory Langlands.Global IsDedekindDomain
open GlobalClassFieldTheory.Reciprocity
open Langlands.ClassFieldTheory.Local (discreteLocalValuation)
open ValuativeRel
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_val)
open NormalizedTwoCocycle.Extension (inl inl_injective projection sectionMap)
open GroupTheory (IsMaximalCommutative isMaximalCommutative_iff_centralizer_eq)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u w

section TameDiagonal

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n r : ℕ}

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A tame inducing tuple is a scalar-power tuple times an integral unit tuple. -/
theorem exists_scalarPower_mul_of_mem_kpTameDiagonalSubgroup (c : ℤ)
    {t : Fin r → Fˣ} (ht : t ∈ kpTameDiagonalSubgroup n r c) :
    ∃ p ∈ torusScalarPowerSubgroup c n r, ∃ u : Fin r → Fˣ,
      (∀ i, u i ∈ FML.unitGroup F) ∧ t = p * u := by
  let m := (r : ℤ) - 1 + 2 * r * c
  let d := n.gcd m.natAbs
  let e := n / d
  obtain ⟨δ, hδ, htδ⟩ := ht
  obtain ⟨a, ha, _, ⟨b, rfl⟩, rfl⟩ := Subgroup.mem_sup.mp hδ
  choose u hu q hq htu using fun i => Subgroup.mem_sup.mp (htδ i)
  choose w hw using hq
  let p : Fin r → Fˣ := fun i => b ^ e * w i ^ n
  refine ⟨p, ?_, fun i => a * u i, fun i => (FML.unitGroup F).mul_mem ha (hu i), ?_⟩
  · have hd : (d : ℤ) ∣ m := Int.natCast_dvd.mpr (Nat.gcd_dvd_right n m.natAbs)
    obtain ⟨k, hk⟩ := hd
    have he : e * d = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n m.natAbs)
    refine ⟨b ^ e, ⟨b ^ k, ?_⟩, fun i => ⟨w i, ?_⟩⟩
    · change (b ^ k) ^ n = (b ^ e) ^ m
      rw [← zpow_natCast _ n, ← zpow_mul, ← zpow_natCast b e, ← zpow_mul, hk]
      congr 1
      rw [← mul_assoc, ← Nat.cast_mul, he, mul_comm]
    · change w i ^ n = (b ^ e * w i ^ n) / (b ^ e)
      rw [mul_comm, mul_div_cancel_right]
  · funext i
    have hi := htu i
    change u i * q i = t i / (a * b ^ e) at hi
    have hwi : w i ^ n = q i := hw i
    rw [eq_div_iff_mul_eq'] at hi
    change t i = (b ^ e * w i ^ n) * (a * u i)
    rw [hwi, ← hi]
    ac_rfl

variable [NeZero n] (hζ : (primitiveRoots n F).Nonempty)

/-- Orthogonality to integral unit tuples for the inverse local Hilbert pairing
places a tuple in the tame maximal isotropic subgroup. -/
theorem mem_kpTameDiagonalSubgroup_of_orthogonal_integral (hn : (n : 𝓀[F]) ≠ 0) (c : ℤ)
    {t : Fin r → Fˣ}
    (ht : ∀ u : Fin r → Fˣ, (∀ i, u i ∈ FML.unitGroup F) →
      torusCommutatorPairing (hilbertNormResiduePairing hζ)⁻¹ c u t = 1) :
    t ∈ kpTameDiagonalSubgroup n r c := by
  let L := (hilbertNormResiduePairing hζ)⁻¹
  have hskew (a b : Fˣ) : L b a = (L a b)⁻¹ := by
    have he : hilbertNormResiduePairing hζ b a = (hilbertNormResiduePairing hζ a b)⁻¹ := by
      rw [hilbertNormResiduePairing_apply, hilbertNormResiduePairing_apply]
      exact eq_inv_of_mul_eq_one_right (hilbertNormResidue_mul_swap hζ a b)
    exact congrArg Inv.inv he
  have hpow (a : rootsOfUnity n F) : a ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity _ _).mp a.property)
  let C := torusCocycle (r := r) L c
  let M := (kpTameDiagonalSubgroup (F := F) n r c).comap (projection C)
  have hmax : IsMaximalCommutative M :=
    (torusCover_maximalAbelian_iff L c M).mpr
      ⟨_, kp_tame_diagonal_maximal_isotropic hζ L (Or.inr rfl) hn r c, rfl⟩
  change sectionMap C t ∈ M
  rw [← (isMaximalCommutative_iff_centralizer_eq M).mp hmax, Subgroup.mem_centralizer_iff]
  intro y hy
  rw [← commutatorElement_eq_one_iff_mul_comm, torusCover_commutator, ← map_one (inl C)]
  apply congrArg (inl C)
  change torusCommutatorPairing L c y.right t = 1
  obtain ⟨p, hp, u, hu, he⟩ := exists_scalarPower_mul_of_mem_kpTameDiagonalSubgroup c
    (show y.right ∈ kpTameDiagonalSubgroup n r c from hy)
  have hp' := torusScalarPowerSubgroup_le_torusRadical L hskew c n hpow hp
  rw [he, map_mul, MonoidHom.mul_apply, (mem_torusRadical_iff L c p).mp hp' t, ht u hu, mul_one]

end TameDiagonal

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}

local notation "V" => KTheory.NumberFieldPlace K
local notation "E" => KTheory.placeCompletion K
local notation "F₀" v => AbsoluteValue.Completion (HeightOneSpectrum.adicAbv K v)
local notation "O" => kpNumberFieldIntegralRings (K := K)

section LocalPower

variable {A : Type w} [CommGroup A]

variable (D : RestrictedProductCocycleData (adelicTameLinearLevel
  (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) r) A)

/-- The local preimage of the scalar-power diagonal subgroup. -/
def kpLocalPowerCenterPreimage (c : ℤ) (v : V) : Subgroup (D.localCocycle v).Extension :=
  ((torusScalarPowerSubgroup (U := (E v)ˣ) c n r).map
    (GroupScheme.GeneralLinear.diagonalMatrixUnits (E v))).comap (projection (D.localCocycle v))

omit [NeZero n] in
/-- The local power-center preimage lies in the covered torus. -/
theorem kpLocalPowerCenterPreimage_le_kpLocalTorusPreimage (c : ℤ) (v : V) :
    kpLocalPowerCenterPreimage D c v ≤ kpLocalTorusPreimage D v := by
  rintro x ⟨t, -, ht⟩
  exact ⟨t, ht⟩

omit [NeZero n] in
private theorem diagonalMatrixUnits_eq_diagonalUnits {L : Type*} [Field L] (t : Fin r → Lˣ) :
    GroupScheme.GeneralLinear.diagonalMatrixUnits L t = diagonalUnits t :=
  Units.ext rfl

omit [NeZero n] in
private theorem mem_kpIntegralRing_of_unitGroup (v : Langlands.Global.FinitePlace K)
    (a : (F₀ v)ˣ) (ha : a ∈ FML.unitGroup (F₀ v)) :
    a.val ∈ (show Subring (F₀ v) from O (.inl v)) := by
  let d := discreteLocalValuation (F₀ v)
  change d a ≤ 1
  rw [← map_one d, ← Valuation.vle_iff_le, Valuation.vle_iff_le (valuation (F₀ v))]
  exact ((Valuation.mem_unitGroup_iff _ _ _).mp ha).le.trans_eq (map_one _).symm

omit [NeZero n] in
private theorem sectionMap_diagonalUnits_mem_liftedLevel (v : Langlands.Global.FinitePlace K)
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) (u : Fin r → (F₀ v)ˣ)
    (hu : ∀ i, u i ∈ FML.unitGroup (F₀ v)) :
    sectionMap (D.localCocycle (.inl v)) (diagonalUnits u) ∈ D.liftedLevel (.inl v) := by
  rw [D.mem_liftedLevel_iff]
  refine ⟨rfl, ?_⟩
  change diagonalUnits u ∈ adelicTameLinearLevel O (kpNumberFieldTamePlaces (K := K) n) r (.inl v)
  rw [adelicTameLinearLevel, ite_eq_left hv]
  change diagonalUnits u ∈ GeneralLinearGroup.integralSubgroup (Fin r)
    (show Subring (F₀ v) from O (.inl v))
  rw [GeneralLinearGroup.mem_integralSubgroup, ← map_inv]
  constructor
  · intro i j
    by_cases h : i = j
    · subst j
      simpa only [diagonalUnits_val, Matrix.diagonal_apply_eq] using
        mem_kpIntegralRing_of_unitGroup v (u i) (hu i)
    · rw [diagonalUnits_val, Matrix.diagonal_apply_ne _ h]
      exact (O (.inl v)).zero_mem
  · intro i j
    by_cases h : i = j
    · subst j
      simpa only [diagonalUnits_val, Matrix.diagonal_apply_eq, Pi.inv_apply] using
        mem_kpIntegralRing_of_unitGroup v (u i)⁻¹ ((FML.unitGroup _).inv_mem (hu i))
    · rw [diagonalUnits_val, Matrix.diagonal_apply_ne _ h]
      exact (O (.inl v)).zero_mem

end LocalPower

namespace WeilHilbertSymbol

variable (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)

variable
  (hc : ∀ v : NumberFieldPlace K, (typeASteinbergProjection r (placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K, (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : NumberFieldPlace K) (α : TypeARoot (r + 1)) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)

local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "Q" => kpNumberFieldLocalBruhatCocycle hζ c hc ρ
local notation "η" => kpNumberFieldPlacePairing hζ

include hcoeff in
/-- The local diagonal commutator formula in level-normalized coordinates. -/
theorem kpNumberFieldLocalDiagonal_commute_iff (v : V)
    {x y : ((D₀).localCocycle v).Extension} {t u : Fin r → (E v)ˣ}
    (hx : x.right = diagonalUnits t) (hy : y.right = diagonalUnits u) :
    Commute x y ↔ torusCommutatorPairing (η v) c t u = 1 := by
  let e := kpNumberFieldLocalBruhatEquiv hζ c hc ρ hJ s hs v
  have hn : (n : E v) ≠ 0 := by
    intro hz
    exact (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : K) ≠ 0)
      ((algebraMap K (E v)).injective (by rw [map_natCast, map_zero, hz]))
  have hpow (a : rootsOfUnity n K) : a ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity _ _).mp a.property)
  have hright (z : ((D₀).localCocycle v).Extension) : (e z).right = z.right := by
    exact kpLevelNormalizedBruhatEquiv_right (hc v) (ρ v) (s v) hn hpow (η v) c z
  have hxy : Commute (e x).right (e y).right := by
    rw [hright, hright, hx, hy]
    exact (Commute.all t u).map (GeneralLinear.Iwasawa.diagonalUnits (F := E v))
  calc
    Commute x y ↔ Commute (e x) (e y) := by
      change x * y = y * x ↔ e x * e y = e y * e x
      rw [← map_mul, ← map_mul, e.injective.eq_iff]
    _ ↔ _ := by
      change e x * e y = e y * e x ↔ _
      rw [← commutatorElement_eq_one_iff_mul_comm, CentralTwoCocycle.commutator_of_commute _ _ _ hxy,
        hright, hright, hx, hy, kpNumberFieldLocalBruhatCocycle_diagonal hζ c hc ρ hcoeff,
        kpNumberFieldLocalBruhatCocycle_diagonal hζ c hc ρ hcoeff, ← torusCommutatorPairing_apply,
        ← map_one (inl (Q v)), (inl_injective (Q v)).eq_iff]

private theorem kpNumberFieldPlaceCommutator_eq_one_iff (v : Langlands.Global.FinitePlace K)
    (t u : Fin r → (F₀ v)ˣ) :
    torusCommutatorPairing (η (.inl v)) c t u = 1 ↔
      torusCommutatorPairing
        (hilbertNormResiduePairing (primitiveRoots_finitePlaceCompletion_nonempty hζ v))⁻¹ c t u = 1 := by
  let e := rootsOfUnityEquivOfRingHom (algebraMap K (F₀ v)) hζ
  let hζv := primitiveRoots_finitePlaceCompletion_nonempty hζ v
  let L := (hilbertNormResiduePairing hζv)⁻¹
  let ηv : (F₀ v)ˣ →* (F₀ v)ˣ →* rootsOfUnity n K := η (.inl v)
  have hval (a b : (F₀ v)ˣ) : ηv a b = e.symm (L a b) := by
    calc
      η (.inl v) a b = placeSteinbergSymbol hζ (.inl v) b a :=
        kpNumberFieldPlacePairing_apply hζ (.inl v) a b
      _ = e.symm (hilbertNormResidue hζv b a) := rfl
      _ = e.symm (L a b) := by
        have hswap : hilbertNormResidue hζv b a = (hilbertNormResidue hζv a b)⁻¹ :=
          eq_inv_of_mul_eq_one_right (hilbertNormResidue_mul_swap hζv a b)
        change e.symm (hilbertNormResidue hζv b a) =
          e.symm ((hilbertNormResiduePairing hζv a b)⁻¹)
        rw [hilbertNormResiduePairing_apply, hswap]
  have htor (p q : Fin r → (F₀ v)ˣ) :
      torusPairing ηv c p q = e.symm (torusPairing L c p q) := by
    rw [torusPairing_apply, torusPairing_apply, map_mul e.symm, map_prod e.symm, map_zpow e.symm]
    simp only [hval]
  change torusCommutatorPairing ηv c t u = 1 ↔ torusCommutatorPairing L c t u = 1
  simp only [torusCommutatorPairing_apply, htor]
  rw [← map_div, map_eq_one_iff e.symm e.symm.injective]

include hcoeff in
/-- At a tame finite place the centralizer of the lifted integral diagonal group in
the covered torus lies in the product of the local power center and the lifted level. -/
theorem kpLocalTameTorus_decomposition_of_commutes (v : Langlands.Global.FinitePlace K)
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    {x : ((D₀).localCocycle (.inl v)).Extension} (hx : x ∈ kpLocalTorusPreimage D₀ (.inl v))
    (hcomm : ∀ y ∈ (D₀).liftedLevel (.inl v) ⊓ kpLocalTorusPreimage D₀ (.inl v), Commute x y) :
    ∃ z ∈ kpLocalPowerCenterPreimage D₀ c (.inl v),
      ∃ k ∈ (D₀).liftedLevel (.inl v) ⊓ kpLocalTorusPreimage D₀ (.inl v), x = z * k := by
  obtain ⟨t, ht⟩ := hx
  rw [diagonalMatrixUnits_eq_diagonalUnits] at ht
  let lift (u : Fin r → (F₀ v)ˣ) := sectionMap ((D₀).localCocycle (.inl v)) (diagonalUnits u)
  have hlift (u : Fin r → (F₀ v)ˣ) (hu : ∀ i, u i ∈ FML.unitGroup (F₀ v)) :
      lift u ∈ (D₀).liftedLevel (.inl v) ⊓ kpLocalTorusPreimage D₀ (.inl v) :=
    ⟨sectionMap_diagonalUnits_mem_liftedLevel D₀ v hv u hu,
      ⟨u, diagonalMatrixUnits_eq_diagonalUnits u⟩⟩
  have htame := mem_kpTameDiagonalSubgroup_of_orthogonal_integral
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
    (natCast_residue_finitePlaceCompletion_ne_zero v (show HeightOneSpectrum.adicAbv K v
      (n : K) = 1 from hv)) c (t := t) fun u hu =>
      (kpNumberFieldPlaceCommutator_eq_one_iff hζ c v u t).mp
        ((kpNumberFieldLocalDiagonal_commute_iff hζ c hc ρ hJ s hs hcoeff (.inl v) rfl ht.symm).mp
          (hcomm (lift u) (hlift u hu)).symm)
  obtain ⟨p, hp, u, hu, htu⟩ := exists_scalarPower_mul_of_mem_kpTameDiagonalSubgroup c htame
  refine ⟨x * (lift u)⁻¹, ⟨p, hp, ?_⟩, lift u, hlift u hu, (inv_mul_cancel_right _ _).symm⟩
  change GroupScheme.GeneralLinear.diagonalMatrixUnits _ p =
    projection ((D₀).localCocycle (.inl v)) (x * (lift u)⁻¹)
  rw [map_mul, map_inv, diagonalMatrixUnits_eq_diagonalUnits, ← ht]
  change diagonalUnits (F := F₀ v) p =
    diagonalUnits (F := F₀ v) t * (diagonalUnits (F := F₀ v) u)⁻¹
  rw [htu, map_mul, mul_inv_cancel_right]

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
