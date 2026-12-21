import Langlands.Covering.KazhdanPatterson.KPLeviScalarPowerCommute
import Langlands.Covering.KazhdanPatterson.CrossBlockCommutator

/-! # Matching the cross-block commutator by a scalar within the block -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson
open GeneralLinear KTheory WeilHilbertSymbol
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open scoped commutatorElement
attribute [local instance] trivialCoefficientAction

/-- Exponent of the determinant of a different block giving the correcting
scalar in rank `m`. -/
def blockCommutatorExponent (n m : ℕ) (c : ℤ) : ℤ :=
  (2*c+1) * Int.gcdB (n : ℤ) ((m : ℤ) * (2*c+1) - 1)

theorem blockCommutatorExponent_spec {n m : ℕ} {c : ℤ} {A : Type*} [Group A]
    (hc : Int.gcd (n : ℤ) ((m : ℤ) * (1+2*c) - 1) = 1) (x : A) (hx : x ^ n = 1) :
    (x ^ blockCommutatorExponent n m c) ^ ((m : ℤ) * (2*c+1) - 1) = x ^ (2*c+1) := by
  rw [add_comm 1] at hc
  let e := (m : ℤ) * (2*c+1) - 1
  have hb := Int.gcd_eq_gcd_ab (n : ℤ) e
  rw [show Int.gcd (n : ℤ) e = 1 from hc, Nat.cast_one] at hb
  have h : x ^ (Int.gcdB (n : ℤ) e * e) = x := by
    have h' := congrArg (fun t : ℤ => x ^ t) hb.symm
    rw [zpow_add,zpow_mul x (n : ℤ), zpow_natCast,hx,one_zpow,one_mul,zpow_one] at h'
    rw [mul_comm]
    exact h'
  change (x ^ ((2*c+1) * Int.gcdB (n : ℤ) e)) ^ e = _
  rw [← zpow_mul,mul_assoc,mul_comm (2*c+1),zpow_mul,h]

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ r c)
  (v : KTheory.NumberFieldPlace K)
local notation "Fv" => placeCompletion K v
local notation "H" => WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v
local notation "S" X:arg => (KPTraceCoverData.datum X).localCocycle v
local notation "Q" => kpNumberFieldLocalBruhatCocycle hζ c C.hc C.ρ v
local notation "hd" => kpNumberFieldLocalBruhatCocycle_diagonal hζ c C.hc C.ρ C.hcoeff v
local notation "hn" => place_degree_ne_zero (n := n) v
local notation "ha" => coefficient_pow (K := K) (n := n)

theorem place_scalar_commutator (a : Fvˣ) (x y : (S C).Extension) (hx : x.right = scalar a) :
    ⁅x,y⁆ = inl (S C) (H a (determinant y.right) ^ ((r : ℤ) * (2*c+1) - 1)) := by
  apply (C.placeBruhat v).injective
  rw [map_commutatorElement,placeBruhat_inl]
  have h := commutator_scalar_lift H c Q hd (kpNumberFieldPlacePairing_swap hζ v) n hn ha a
    (C.placeBruhat v x) (C.placeBruhat v y) ((C.placeBruhat_right v x).trans hx)
  rw [placeBruhat_right] at h
  exact h

variable (B : BlockShape r) (X : ∀ i, KPTraceCoverData hζ (B.size i) c) (hr : 0 < r)

theorem place_cross_commutator {i j : Fin B.length} (hji : j ≠ i)
    (g : GeneralLinear (B.size j) Fv) (h : GeneralLinear (B.size i) Fv)
    (x y : (S C).Extension) (hx : x.right = ambientBlock B j g)
    (hy : y.right = ambientBlock B i h) :
    ⁅x,y⁆ = inl (S C) (H (determinant g) (determinant h) ^ (2*c+1)) := by
  apply (C.placeBruhat v).injective
  rw [map_commutatorElement,placeBruhat_inl]
  exact ambientCrossBlockCommutator B Q H c hd (kpNumberFieldPlacePairing_swap hζ v) n hn ha hji
    g h _ _ ((C.placeBruhat_right v x).trans hx) ((C.placeBruhat_right v y).trans hy)

include X hr in
theorem place_block_scalar_commutator (i : Fin B.length) (a : Fvˣ)
    (h : GeneralLinear (B.size i) Fv) (z y : (S C).Extension)
    (hz : z.right = ambientBlock B i (scalar a)) (hy : y.right = ambientBlock B i h) :
    ⁅z,y⁆ = inl (S C) (H a (determinant h) ^ ((B.size i : ℤ) * (2*c+1) - 1)) := by
  let f := C.placeBlockInclusion v B X hr i
  let u := sectionMap (S (X i)) (scalar a)
  let w := sectionMap (S (X i)) h
  have hu : (f u).right = z.right := (C.placeBlockInclusion_right v B X hr i u).trans hz.symm
  have hw : (f w).right = y.right := (C.placeBlockInclusion_right v B X hr i w).trans hy.symm
  have hzy : Commute z.right y.right := by
    rw [hz,hy]
    exact (show Commute (scalar a) h from
      (Subgroup.mem_center_iff.mp (scalarToCenter a).property h).symm).map (ambientBlock B i)
  have he : ⁅z,y⁆ = ⁅f u,f w⁆ := by
    rw [CentralTwoCocycle.commutator_of_commute _ z y hzy,
      CentralTwoCocycle.commutator_of_commute _ (f u) (f w) (by rwa [hu,hw]),hu,hw]
  rw [he,← map_commutatorElement,(X i).place_scalar_commutator v a u w rfl]
  exact C.placeBlockInclusion_inl v B X hr i _

include X hr in
/-- The exponent is independent of the place, so the correction can be
chosen on ideles. Both commutators are independent of the lifts. -/
theorem place_block_correction {i j : Fin B.length} (hji : j ≠ i)
    (hc : Int.gcd (n : ℤ) ((B.size i : ℤ) * (1+2*c) - 1) = 1)
    (g : GeneralLinear (B.size j) Fv) (h : GeneralLinear (B.size i) Fv)
    (x z y : (S C).Extension) (hx : x.right = ambientBlock B j g)
    (hz : z.right = ambientBlock B i (scalar (determinant g ^ blockCommutatorExponent n (B.size i) c)))
    (hy : y.right = ambientBlock B i h) : ⁅x,y⁆ = ⁅z,y⁆ := by
  rw [C.place_cross_commutator v B hji g h x y hx hy,
    C.place_block_scalar_commutator v B X hr i _ h z y hz hy,map_zpow H,MonoidHom.zpow_apply,
    blockCommutatorExponent_spec hc _ (coefficient_pow _)]

end KPTraceCoverData
end Langlands.KazhdanPatterson
