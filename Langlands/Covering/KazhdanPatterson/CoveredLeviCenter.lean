import Langlands.Covering.KazhdanPatterson.DeterminantPowerSpecialPair
import Langlands.Representation.Classification.ProductLeviCentralCharacter

/-! # Commutators with central elements of the covered Levi

Kaplan–Lapid–Zou, Lemma 4.1 (5), in the block model `blockLeviCocycle` of the cover of a standard
Levi subgroup. Assume that every block cocycle with its determinant twist has the
Kazhdan–Patterson torus law, that `H` is skew-symmetric and that the coefficients have exponent
dividing `e` with `e ≠ 0` in `F`. Then the commutator of a lift of
`diag(t₁ I_{r₁}, …, t_k I_{r_k})` with a lift of `g = diag(g₁, …, g_k)` is
`H(∏ᵢ tᵢ^{rᵢ}, ∏ⱼ det gⱼ)^(2c+1) (∏ⱼ H(tⱼ, det gⱼ))⁻¹` (4.3e). If moreover the elements `a` with
`H(a, b) = 1` for all `b` are exactly the `e`-th powers, this describes the centre of the cover
(4.3f), and the central lifts of `diag(tᵢ I_{rᵢ})` with every `tᵢ^{rᵢ}` an `e`-th power are those
with every `tᵢ` an `e`-th power (4.3g). -/

namespace Langlands

open Subgroup
open GeneralLinear (BlockShape determinant scalar scalarToCenter)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction

namespace CentralTwoCocycle

variable {G : Type*} [Group G] {A : Type*} [CommGroup A]

/-- The commutator character is multiplicative in the central argument. -/
theorem centralCommutatorCharacter_mul (σ : CentralTwoCocycle G A) (z w : center G) (g : G) :
    σ.centralCommutatorCharacter (z * w) g =
      σ.centralCommutatorCharacter z g * σ.centralCommutatorCharacter w g := by
  let x := sectionMap σ z.val
  let x' := sectionMap σ w.val
  let y := sectionMap σ g
  have hc (u : σ.Extension) (hu : u.right ∈ center G) : Commute u.right y.right :=
    (Subgroup.mem_center_iff.mp hu y.right).symm
  have hxx : (x * x').right ∈ center G := (z * w).property
  have h1 := commutatorElement_mul_left_eq_conj_mul x x' y
  rw [commutator_of_commute σ (x * x') y (hc _ hxx), commutator_of_commute σ x' y (hc _ w.property),
    commutator_of_commute σ x y (hc _ z.property)] at h1
  rw [Subgroup.mem_center_iff.mp (inl_mem_center σ _) x, mul_inv_cancel_right, ← map_mul] at h1
  have h2 := NormalizedTwoCocycle.Extension.inl_injective σ h1
  change σ ((z * w).val, g) / σ (g, (z * w).val) =
    σ (z.val, g) / σ (g, z.val) * (σ (w.val, g) / σ (g, w.val))
  rw [mul_comm (σ (z.val, g) / σ (g, z.val))]
  exact h2

end CentralTwoCocycle

namespace KazhdanPatterson

variable {F : Type*} [Field F] {A : Type*} [CommGroup A] (H : Fˣ →* Fˣ →* A) (c : ℤ) {r : ℕ}
  (B : BlockShape r) (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)

/-- The character `g ↦ H(∏ᵢ tᵢ^{rᵢ}, ∏ⱼ det gⱼ)^(2c+1) (∏ⱼ H(tⱼ, det gⱼ))⁻¹` of the Levi that
appears in Kaplan–Lapid–Zou (4.3e). -/
def blockScalarCommutatorCharacter (t : Fin B.length → Fˣ) : B.Levi F →* A :=
  ((H (∏ i, t i ^ B.size i)).comp (diagonalDeterminant.comp (blockDeterminants B))) ^ (2 * c + 1) /
    ∏ j, (H (t j)).comp ((Pi.evalMonoidHom (fun _ : Fin B.length => Fˣ) j).comp
      (blockDeterminants B))

theorem blockScalarCommutatorCharacter_apply (t : Fin B.length → Fˣ) (g : B.Levi F) :
    blockScalarCommutatorCharacter H c B t g =
      H (∏ i, t i ^ B.size i) (∏ j, determinant (g j)) ^ (2 * c + 1) *
        (∏ j, H (t j) (determinant (g j)))⁻¹ := by
  simp [blockScalarCommutatorCharacter, MonoidHom.zpow_apply,
    MonoidHom.finsetProd_apply, div_eq_mul_inv]

private theorem character_eq_prod_mulSingle (χ : B.Levi F →* A) (g : B.Levi F) :
    χ g = ∏ j, χ (Pi.mulSingle j (g j)) := by
  let ψ : B.Levi F →* A := ∏ j, (χ.comp (MonoidHom.mulSingle _ j)).comp (Pi.evalMonoidHom _ j)
  have hψ (g : B.Levi F) : ψ g = ∏ j, χ (Pi.mulSingle j (g j)) := by
    simp only [ψ, MonoidHom.finsetProd_apply, MonoidHom.comp_apply, MonoidHom.mulSingle_apply,
      Pi.evalMonoidHom_apply]
  have hext : χ = ψ := by
    refine MonoidHom.pi_ext fun i x => ?_
    rw [hψ, Finset.prod_eq_single i]
    · rw [Pi.mulSingle_eq_same]
    · intro j _ hj
      rw [Pi.mulSingle_eq_of_ne hj, Pi.mulSingle_one, map_one]
    · simp
  exact (DFunLike.congr_fun hext g).trans (hψ g)

variable (hτ : ∀ (i : Fin B.length) (t u : Fin (B.size i) → Fˣ),
    (κ i).pointwiseMul (determinantTwist H c)
      (GeneralLinear.Iwasawa.diagonalUnits t, GeneralLinear.Iwasawa.diagonalUnits u) =
      torusPairing H c t u)
  (hskew : ∀ a b, H b a = (H a b)⁻¹) (e : ℕ) (he : (e : F) ≠ 0) (hexp : ∀ a : A, a ^ e = 1)

private theorem blockDeterminants_blockScalarToCenter (t : Fin B.length → Fˣ) :
    blockDeterminants B (B.blockScalarToCenter F t).val = fun i => t i ^ B.size i := by
  funext i
  change determinant (scalar (t i) : GeneralLinear (B.size i) F) = _
  rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]

private theorem blockLeviCocycle_scalar_single (t : Fin B.length → Fˣ) (j : Fin B.length)
    (g : GeneralLinear (B.size j) F) :
    blockLeviCocycle B κ H c ((B.blockScalarToCenter F t).val, leviBlockInclusion B j g) =
      κ j (scalar (t j), g) * torusPairing H c (fun i => t i ^ B.size i)
        (Pi.mulSingle j (determinant g)) := by
  rw [blockLeviCocycle_apply, blockInternalCocycle_apply, Finset.prod_eq_single j,
    blockDeterminants_leviBlockInclusion]
  · have h1 : ((B.blockScalarToCenter F t).val j, leviBlockInclusion B j g j) =
        (scalar (t j), g) := by
      change (scalar (t j), (Pi.mulSingle j g : B.Levi F) j) = _
      rw [Pi.mulSingle_eq_same]
    rw [h1, blockDeterminants_blockScalarToCenter]
  · intro i _ hi
    change κ i (scalar (t i), (Pi.mulSingle j g : B.Levi F) i) = 1
    rw [Pi.mulSingle_eq_of_ne hi, NormalizedTwoCocycle.one_right]
  · simp

private theorem blockLeviCocycle_single_scalar (t : Fin B.length → Fˣ) (j : Fin B.length)
    (g : GeneralLinear (B.size j) F) :
    blockLeviCocycle B κ H c (leviBlockInclusion B j g, (B.blockScalarToCenter F t).val) =
      κ j (g, scalar (t j)) * torusPairing H c (Pi.mulSingle j (determinant g))
        (fun i => t i ^ B.size i) := by
  rw [blockLeviCocycle_apply, blockInternalCocycle_apply, Finset.prod_eq_single j,
    blockDeterminants_leviBlockInclusion]
  · have h1 : (leviBlockInclusion B j g j, (B.blockScalarToCenter F t).val j) =
        (g, scalar (t j)) := by
      change ((Pi.mulSingle j g : B.Levi F) j, scalar (t j)) = _
      rw [Pi.mulSingle_eq_same]
    rw [h1, blockDeterminants_blockScalarToCenter]
  · intro i _ hi
    change κ i ((Pi.mulSingle j g : B.Levi F) i, scalar (t i)) = 1
    rw [Pi.mulSingle_eq_of_ne hi, NormalizedTwoCocycle.one_left]
  · simp

include hτ hskew he hexp in
/-- Under the torus law `hτ`, skew-symmetry of `H` and the exponent hypotheses, the commutator
character of `diag(t₁ I_{r₁}, …, t_k I_{r_k})` at an element `g` of block `j` is
`H(∏ᵢ tᵢ^{rᵢ}, det g)^(2c+1) H(t_j, det g)⁻¹`. -/
theorem commutatorCharacter_blockScalarToCenter_single (t : Fin B.length → Fˣ) (j : Fin B.length)
    (g : GeneralLinear (B.size j) F) :
    (blockLeviCocycle B κ H c).centralCommutatorCharacter (B.blockScalarToCenter F t)
        (leviBlockInclusion B j g) =
      H (∏ i, t i ^ B.size i) (determinant g) ^ (2 * c + 1) * (H (t j) (determinant g))⁻¹ := by
  have hτj := scalarCommutatorCharacter_eq H c ((κ j).pointwiseMul (determinantTwist H c)) (hτ j)
    hskew e he hexp (t j) g
  rw [CentralTwoCocycle.centralCommutatorCharacter_apply] at hτj ⊢
  change (κ j (scalar (t j), g) * H (determinant (scalar (t j) : GeneralLinear (B.size j) F))
      (determinant g) ^ c) / (κ j (g, scalar (t j)) * H (determinant g)
      (determinant (scalar (t j) : GeneralLinear (B.size j) F)) ^ c) = _ at hτj
  rw [blockLeviCocycle_scalar_single, blockLeviCocycle_single_scalar, mul_div_mul_comm,
    ← torusCommutatorPairing_apply, torusCommutatorPairing_eq H hskew, diagonalDeterminant_apply,
    diagonalDeterminant_apply, Fintype.prod_pi_mulSingle']
  have hprod : ∏ i, H (t i ^ B.size i) ((Pi.mulSingle j (determinant g) : Fin B.length → Fˣ) i) =
      H (t j ^ B.size j) (determinant g) := by
    rw [Finset.prod_eq_single j]
    · rw [Pi.mulSingle_eq_same]
    · intro i _ hi
      rw [Pi.mulSingle_eq_of_ne hi, map_one]
    · simp
  rw [hprod]
  set d := determinant g
  set X := H (t j) d
  have hdetA : determinant (scalar (t j) : GeneralLinear (B.size j) F) = t j ^ B.size j := by
    rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
  have h1 : H (t j ^ B.size j) d = X ^ (B.size j : ℤ) := by
    rw [map_pow, MonoidHom.pow_apply, zpow_natCast]
  have h2 : H d (t j ^ B.size j) = X ^ (-(B.size j : ℤ)) := by
    rw [hskew, h1, zpow_neg]
  rw [hdetA, h1, h2, mul_div_mul_comm, ← zpow_mul, ← zpow_mul] at hτj
  have h3 : X ^ ((B.size j : ℤ) * c) / X ^ (-(B.size j : ℤ) * c) =
      X ^ (2 * (B.size j : ℤ) * c) := by
    rw [div_eq_mul_inv, ← zpow_neg, ← zpow_add]
    congr 1
    ring
  rw [h3] at hτj
  have hK : κ j (scalar (t j), g) / κ j (g, scalar (t j)) = X ^ ((B.size j : ℤ) - 1) := by
    rw [eq_mul_inv_of_mul_eq hτj, ← zpow_neg, ← zpow_add]
    congr 1
    ring
  rw [hK, h1, mul_div_assoc', mul_comm (X ^ ((B.size j : ℤ) - 1)), mul_div_assoc, div_eq_mul_inv,
    ← zpow_neg, ← zpow_add, ← zpow_neg_one]
  congr 2
  ring

include hτ hskew he hexp in
/-- Kaplan–Lapid–Zou (4.3e): under the torus law `hτ`, skew-symmetry of `H` and the exponent
hypotheses, the commutator character of `diag(t₁ I_{r₁}, …, t_k I_{r_k})` at
`g = diag(g₁, …, g_k)` is `H(∏ᵢ tᵢ^{rᵢ}, ∏ⱼ det gⱼ)^(2c+1) (∏ⱼ H(tⱼ, det gⱼ))⁻¹`. -/
theorem commutatorCharacter_blockScalarToCenter (t : Fin B.length → Fˣ) (g : B.Levi F) :
    (blockLeviCocycle B κ H c).centralCommutatorCharacter (B.blockScalarToCenter F t) g =
      H (∏ i, t i ^ B.size i) (∏ j, determinant (g j)) ^ (2 * c + 1) *
        (∏ j, H (t j) (determinant (g j)))⁻¹ := by
  rw [character_eq_prod_mulSingle B]
  have hj (j : Fin B.length) := commutatorCharacter_blockScalarToCenter_single H c B κ hτ hskew e he
    hexp t j (g j)
  simp only [leviBlockInclusion, MonoidHom.mulSingle_apply] at hj
  simp only [hj, Finset.prod_mul_distrib, Finset.prod_inv_distrib, map_prod, Finset.prod_zpow]

include hτ hskew he hexp in
/-- Kaplan–Lapid–Zou (4.3e) as an equality of characters: under the hypotheses of
`commutatorCharacter_blockScalarToCenter`, the commutator character of the block scalars `t` is
`blockScalarCommutatorCharacter H c B t`. -/
theorem centralCommutatorCharacter_blockScalarToCenter (t : Fin B.length → Fˣ) :
    (blockLeviCocycle B κ H c).centralCommutatorCharacter (B.blockScalarToCenter F t) =
      blockScalarCommutatorCharacter H c B t :=
  MonoidHom.ext fun g => by
    rw [commutatorCharacter_blockScalarToCenter H c B κ hτ hskew e he hexp t g,
      blockScalarCommutatorCharacter_apply]

include hτ hskew he hexp in
/-- Kaplan–Lapid–Zou (4.3e) for lifts, under the hypotheses of
`commutatorCharacter_blockScalarToCenter`: the commutator of a lift of
`diag(t₁ I_{r₁}, …, t_k I_{r_k})` with a lift of `g`. -/
theorem blockScalar_commutator (t : Fin B.length → Fˣ) (x y : (blockLeviCocycle B κ H c).Extension)
    (hx : x.right = (B.blockScalarToCenter F t).val) :
    ⁅x, y⁆ = inl (blockLeviCocycle B κ H c)
      (H (∏ i, t i ^ B.size i) (∏ j, determinant (y.right j)) ^ (2 * c + 1) *
        (∏ j, H (t j) (determinant (y.right j)))⁻¹) := by
  have hc : x.right ∈ center (B.Levi F) := hx ▸ (B.blockScalarToCenter F t).property
  rw [CentralTwoCocycle.commutator_of_commute _ x y
      (Subgroup.mem_center_iff.mp hc y.right).symm,
    ← commutatorCharacter_blockScalarToCenter H c B κ hτ hskew e he hexp t y.right,
    CentralTwoCocycle.centralCommutatorCharacter_apply, hx]

include hτ hskew he hexp in
private theorem commutatorCharacter_single_eq (t : Fin B.length → Fˣ) (j : Fin B.length)
    (g : GeneralLinear (B.size j) F) :
    (blockLeviCocycle B κ H c).centralCommutatorCharacter (B.blockScalarToCenter F t)
        (leviBlockInclusion B j g) =
      H ((∏ i, t i ^ B.size i) ^ (2 * c + 1) / t j) (determinant g) := by
  rw [commutatorCharacter_blockScalarToCenter_single H c B κ hτ hskew e he hexp, map_div, map_zpow,
    MonoidHom.div_apply, MonoidHom.zpow_apply, div_eq_mul_inv]

private theorem exists_det_eq (j : Fin B.length) (b : Fˣ) :
    ∃ g : GeneralLinear (B.size j) F, determinant g = b := by
  refine ⟨GeneralLinear.Iwasawa.diagonalUnits (Pi.mulSingle ⟨0, B.positive j⟩ b), ?_⟩
  rw [determinant_diagonalUnits, diagonalDeterminant_apply, Fintype.prod_pi_mulSingle']

include hτ hskew he hexp in
/-- Kaplan–Lapid–Zou (4.3f) in the block model: under the hypotheses of
`commutatorCharacter_blockScalarToCenter`, if the elements `a` with `H(a, b) = 1` for all
`b` are exactly the `e`-th powers, a lift is central exactly when it lies over
`diag(t₁ I_{r₁}, …, t_k I_{r_k})` with every `(∏ᵢ tᵢ^{rᵢ})^(2c+1) / tⱼ` an `e`-th power. -/
theorem mem_center_blockLevi_iff (hrad : ∀ a : Fˣ, (∀ b, H a b = 1) ↔ ∃ u : Fˣ, u ^ e = a)
    (x : (blockLeviCocycle B κ H c).Extension) :
    x ∈ center (blockLeviCocycle B κ H c).Extension ↔
      ∃ t : Fin B.length → Fˣ, x.right = (B.blockScalarToCenter F t).val ∧
        ∀ j, ∃ u : Fˣ, u ^ e = (∏ i, t i ^ B.size i) ^ (2 * c + 1) / t j := by
  constructor
  · intro hx
    have hz := (blockLeviCocycle B κ H c).right_mem_center hx
    have hz' := hz
    rw [Subgroup.center_pi] at hz'
    have hs (i : Fin B.length) : ∃ a : Fˣ, scalar a = x.right i := by
      have : x.right i ∈ center (GeneralLinear (B.size i) F) := hz' i (Set.mem_univ i)
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at this
      exact this
    choose t ht using hs
    have hxt : x.right = (B.blockScalarToCenter F t).val := funext fun i => (ht i).symm
    refine ⟨t, hxt, fun j => (hrad _).mp fun b => ?_⟩
    obtain ⟨g, hg⟩ := exists_det_eq B j b
    have h0 := ((blockLeviCocycle B κ H c).mem_center_iff_centralCommutatorCharacter x hz).mp hx
      (leviBlockInclusion B j g)
    have hzt : (⟨x.right, hz⟩ : center (B.Levi F)) = B.blockScalarToCenter F t := Subtype.ext hxt
    rw [hzt, commutatorCharacter_single_eq H c B κ hτ hskew e he hexp, hg] at h0
    exact h0
  · rintro ⟨t, hxt, hu⟩
    have hz : x.right ∈ center (B.Levi F) := hxt ▸ (B.blockScalarToCenter F t).property
    refine ((blockLeviCocycle B κ H c).mem_center_iff_centralCommutatorCharacter x hz).mpr
      fun g => ?_
    have hzt : (⟨x.right, hz⟩ : center (B.Levi F)) = B.blockScalarToCenter F t := Subtype.ext hxt
    rw [hzt, character_eq_prod_mulSingle B]
    refine Finset.prod_eq_one fun j _ => ?_
    have h1 := commutatorCharacter_single_eq H c B κ hτ hskew e he hexp t j (g j)
    simp only [leviBlockInclusion, MonoidHom.mulSingle_apply] at h1
    rw [h1]
    exact (hrad _).mpr (hu j) _

include hτ hskew he hexp in
/-- Kaplan–Lapid–Zou (4.3g) in the block model: under the hypothesis of
`mem_center_blockLevi_iff`, a lift of `diag(t₁ I_{r₁}, …, t_k I_{r_k})` with every `tᵢ^{rᵢ}` an
`e`-th power is central exactly when every `tᵢ` is an `e`-th power. -/
theorem mem_center_blockLevi_iff_of_pow (hrad : ∀ a : Fˣ, (∀ b, H a b = 1) ↔ ∃ u : Fˣ, u ^ e = a)
    (t : Fin B.length → Fˣ) (hlrg : ∀ i, ∃ v : Fˣ, v ^ e = t i ^ B.size i)
    (x : (blockLeviCocycle B κ H c).Extension) (hx : x.right = (B.blockScalarToCenter F t).val) :
    x ∈ center (blockLeviCocycle B κ H c).Extension ↔ ∀ i, ∃ u : Fˣ, u ^ e = t i := by
  choose v hv using hlrg
  have hP : (∏ i, t i ^ B.size i) ^ (2 * c + 1) = ((∏ i, v i) ^ (2 * c + 1)) ^ e := by
    rw [← Finset.prod_congr rfl fun i _ => hv i, Finset.prod_pow, ← zpow_natCast, ← zpow_natCast,
      ← zpow_mul, ← zpow_mul, mul_comm]
  rw [mem_center_blockLevi_iff H c B κ hτ hskew e he hexp hrad]
  constructor
  · rintro ⟨t', ht', hu⟩ i
    have htt : t' = t := (B.blockScalarToCenter_bijective F).1 (Subtype.ext (ht'.symm.trans hx))
    subst htt
    obtain ⟨u, hu⟩ := hu i
    refine ⟨(∏ j, v j) ^ (2 * c + 1) / u, ?_⟩
    rw [div_pow, hu, ← hP, div_div_cancel]
  · intro hu
    refine ⟨t, hx, fun j => ?_⟩
    obtain ⟨u, hu⟩ := hu j
    exact ⟨(∏ i, v i) ^ (2 * c + 1) / u, by rw [div_pow, hu, ← hP]⟩

end KazhdanPatterson

end Langlands
