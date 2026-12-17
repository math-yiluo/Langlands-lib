import Langlands.Covering.KazhdanPatterson.KPLeviPlaceInclusion
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceIntegralComparison

/-! # Restricted products of block inclusions on power determinants -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson.KPTraceCoverData
open Filter IsDedekindDomain NumberField KTheory GeneralLinear WeilHilbertSymbol
open GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ r c)
open GeneralLinearGroup (integralSubgroup)
open ValuativeRel
local notation "T" => kpNumberFieldTamePlaces (K := K) n
local notation "L" m:arg w:arg => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K)) T m w

section Finite
variable (p : HeightOneSpectrum (𝓞 K))
local notation "v" => (Sum.inl p : NumberFieldPlace K)
local notation "F" => (HeightOneSpectrum.adicAbv K p).Completion
local notation "O" => FML.ringOfIntegers F
local notation "U" m:arg => integralSubgroup (Fin m) O
local notation "S" X:arg => (KPTraceCoverData.datum X).localCocycle v

omit [NeZero n] in
theorem tameLevel_eq_integral (hv : v ∈ T) (m : ℕ) : L m v = U m := by
  rw [adelicTameLinearLevel,ite_eq_left hv,kpNumberFieldIntegralRings_finite_eq p]
  rfl

/-- The integral section of the place extension, with domain expressed
using the valuation on the completion. -/
def tameSection (hv : v ∈ T) : U r →* (S C).Extension :=
  (C.datum.levelLift v).comp (Subgroup.inclusion (tameLevel_eq_integral p hv r).ge)

variable (B : BlockShape r) (X : ∀ i, KPTraceCoverData hζ (B.size i) c) (hr : 0 < r)

theorem placeBlockInclusion_tame (hv : v ∈ T) (i : Fin B.length)
    (x : (S (X i)).Extension) (hx : x ∈ (X i).datum.liftedLevel v)
    (hpow : x.right ∈ determinantPowerSubgroup n (B.size i) F) :
    C.placeBlockInclusion v B X hr i x ∈ C.datum.liftedLevel v := by
  let b : O := ⟨(n : F)⁻¹, kpFinitePlace_inv_degree_mem_integer p hv⟩
  have hn := kpFinitePlace_natCast_ne_zero (n := n) p
  have hu : IsUnit (n : O) :=
    ⟨⟨n, b, Subtype.ext (mul_inv_cancel₀ hn), Subtype.ext (inv_mul_cancel₀ hn)⟩, rfl⟩
  let a : U (B.size i) →* U r :=
    ((ambientBlock B i).comp (U (B.size i)).subtype).codRestrict _
      (fun z => ambientBlock_mem_integral B O i z.property)
  let f := (C.placeBlockInclusion v B X hr i).comp ((X i).tameSection p hv)
  let g := (C.tameSection p hv).comp a
  have hf (z) : projection (S C) (f z) = ambientBlock B i z.val :=
    C.placeBlockInclusion_right v B X hr i _
  have hg (z) : projection (S C) (g z) = ambientBlock B i z.val := rfl
  obtain ⟨k,rfl⟩ := hx
  let y : U (B.size i) := ⟨k.val,(tameLevel_eq_integral p hv _).le k.property⟩
  have he := eq_of_integral_power_splittings («F» := F) (B.positive i) (projection (S C))
    (ambientBlock B i) hu (S C).ker_projection_le_center
    ((S C).ker_projection_pow n coefficient_pow) hf hg y hpow
  change f y ∈ _
  rw [he]
  exact ⟨⟨(a y).val,(tameLevel_eq_integral p hv _).ge (a y).property⟩,rfl⟩

end Finite

variable (B : BlockShape r) (X : ∀ i, KPTraceCoverData hζ (B.size i) c) (hr : 0 < r)

/-- Families of covering elements with power determinant at every place. -/
def powerFamilies : Subgroup C.datum.RestrictedLocalCovers where
  carrier := {x | ∀ v, (x v).right ∈ determinantPowerSubgroup n r (placeCompletion K v)}
  one_mem' _ := one_mem _
  mul_mem' hx hy v := mul_mem (hx v) (hy v)
  inv_mem' hx v := inv_mem (hx v)

/-- The place maps preserve restrictedness on the power subgroup. -/
def restrictedBlockInclusion (i : Fin B.length) :
    (X i).powerFamilies →* C.datum.RestrictedLocalCovers where
  toFun x := ⟨fun v => C.placeBlockInclusion v B X hr i (x.val v), by
    filter_upwards [x.val.eventually, eventually_kpNumberFieldTamePlaces (K := K) n] with v hx hv
    cases v with
    | inl p => exact C.placeBlockInclusion_tame p B X hr hv i _ hx (x.property (.inl p))
    | inr w => exact False.elim hv⟩
  map_one' := by apply RestrictedProduct.ext; intro v; exact map_one (C.placeBlockInclusion v B X hr i)
  map_mul' _ _ := by apply RestrictedProduct.ext; intro v; exact map_mul (C.placeBlockInclusion v B X hr i) _ _

@[simp] theorem restrictedBlockInclusion_apply (i : Fin B.length)
    (x : (X i).powerFamilies) (v : NumberFieldPlace K) :
    C.restrictedBlockInclusion B X hr i x v = C.placeBlockInclusion v B X hr i (x.val v) := rfl

theorem restrictedBlockInclusion_commute {i j : Fin B.length} (hij : i ≠ j)
    (x : (X i).powerFamilies) (y : (X j).powerFamilies) :
    Commute (C.restrictedBlockInclusion B X hr i x) (C.restrictedBlockInclusion B X hr j y) := by
  unfold Commute SemiconjBy
  apply RestrictedProduct.ext
  intro v
  exact C.placeBlockInclusion_commute v B X hr hij (x.val v) (y.val v) (x.property v)

/-- The inclusion preserves the relation used to multiply the central coordinates. -/
theorem restrictedBlockInclusion_mem_ker (i : Fin B.length) (x : (X i).powerFamilies)
    (hx : x.val ∈ (X i).datum.coverMap.ker) :
    C.restrictedBlockInclusion B X hr i x ∈ C.datum.coverMap.ker := by
  obtain ⟨h,hprod⟩ := ((X i).datum.mem_ker_coverMap_iff _).mp hx
  have he (v : NumberFieldPlace K) : C.restrictedBlockInclusion B X hr i x v =
      inl (C.datum.localCocycle v) (x.val v).left := by
    rw [restrictedBlockInclusion_apply, ← C.placeBlockInclusion_inl v B X hr i]
    exact congrArg _ (NormalizedTwoCocycle.Extension.ext rfl (h v))
  apply (C.datum.mem_ker_coverMap_iff _).mpr
  constructor
  · intro v
    rw [he v]
    rfl
  · simp only [he]
    exact hprod

end Langlands.KazhdanPatterson.KPTraceCoverData
