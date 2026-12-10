import Langlands.Representation.RealReductive.EllipticCartanComponentAverage
import Langlands.Representation.RealReductive.ZeroReductiveCompactCartan

/-! # The Weyl group of the compact Cartan in the identity component -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  (hI : R.IsInnerType) (hconn : R.IsConnectedRealPoints) (hell : R.IsEllipticCartan 𝔥)

local notation "D" => R.zeroGroup
local notation "H" => Subgroup.connectedComponentOfOne D
local notation "B" => R.cartanSubgroup 𝔥
local notation "B₀" => compactCartanSubgroup (R.zeroReductive hI) (R.zeroCartanSubalgebra hI 𝔥)
local notation "N" => Subgroup.normalizer (B : Set D)
local notation "N₀" => weylNormalizer H B₀
local notation "W" => R.cartanWeylGroup 𝔥
local notation "J" => R.cartanIdentityComponentWeylSubgroup 𝔥
local notation "πQ" => R.cartanNormalizerComponentMap 𝔥
local notation "πW" => QuotientGroup.mk' (Subgroup.subgroupOf B N)

attribute [local instance] connectedComponentNormal

include hconn hell in
private theorem exists_center_mul_of_mem_cartan {b : D} (hb : b ∈ B) :
    ∃ z ∈ B ⊓ Subgroup.center D, ∃ y ∈ B₀, z * y = b := by
  obtain ⟨z, hz, y, hy, he⟩ := exists_center_mul_of_mem_ellipticCartan hconn hI hell ⟨b, hb⟩
  refine ⟨z, ⟨z.2, hz⟩, y, ?_, congrArg Subtype.val he⟩
  rw [R.compactCartanSubgroup_zeroCartanSubalgebra hI hell.1.1]
  exact ⟨y.2, (continuous_subtype_val.mapsTo_connectedComponent (1 : B)) hy⟩

private theorem conj_apply_eq_of_mem_center (g z : D) (hz : z ∈ Subgroup.center D) :
    MulAut.conj g z = z := by
  change g * z * g⁻¹ = z
  rw [Subgroup.mem_center_iff.mp hz g, mul_assoc, mul_inv_cancel, mul_one]

include hconn hell in
/-- The compact Cartan obtained from an elliptic Cartan has the same normalizer in `⁰G`
as the original Cartan. -/
theorem normalizer_compactCartanSubgroup_zeroCartanSubalgebra :
    Subgroup.normalizer (B₀ : Set D) = N := by
  ext g
  constructor
  · intro hg
    have preserve (n : D) (hn : n ∈ Subgroup.normalizer (B₀ : Set D)) {b : D} (hb : b ∈ B) :
        MulAut.conj n b ∈ B := by
      obtain ⟨z, hz, y, hy, rfl⟩ := exists_center_mul_of_mem_cartan hI hconn hell hb
      have hy' : MulAut.conj n y ∈ B₀ := (Subgroup.mem_normalizer_iff.mp hn y).mp hy
      rw [R.compactCartanSubgroup_zeroCartanSubalgebra hI hell.1.1] at hy'
      rw [map_mul, conj_apply_eq_of_mem_center n z hz.2]
      exact (B).mul_mem hz.1 hy'.1
    apply Subgroup.mem_normalizer_iff.mpr
    intro b
    constructor
    · exact preserve g hg
    · intro hb
      have h := preserve g⁻¹ ((Subgroup.normalizer (B₀ : Set D)).inv_mem hg) hb
      change g⁻¹ * (g * b * g⁻¹) * (g⁻¹)⁻¹ ∈ B at h
      simpa only [inv_inv, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using h
  · intro hg
    have hgH : g ∈ Subgroup.normalizer (H : Set D) := by
      rw [Subgroup.normalizer_eq_top]
      exact Subgroup.mem_top g
    apply Subgroup.mem_normalizer_iff.mpr
    intro b
    simp only [R.compactCartanSubgroup_zeroCartanSubalgebra hI hell.1.1, Subgroup.mem_inf]
    exact and_congr (Subgroup.mem_normalizer_iff.mp hg b) (Subgroup.mem_normalizer_iff.mp hgH b)

include hconn hell in
/-- The compact Cartan obtained from an elliptic Cartan has centralizer equal to the original
Cartan in `⁰G`. -/
theorem centralizer_compactCartanSubgroup_zeroCartanSubalgebra :
    Subgroup.centralizer (B₀ : Set D) = B := by
  ext g
  constructor
  · intro hg
    apply (mem_cartanSubgroup_iff_mem_centralizer hI hconn hell.1.1 g).mpr
    apply Subgroup.mem_centralizer_iff.mpr
    intro b hb
    obtain ⟨z, hz, y, hy, rfl⟩ := exists_center_mul_of_mem_cartan hI hconn hell hb
    rw [mul_assoc, Subgroup.mem_centralizer_iff.mp hg y hy, ← mul_assoc,
      ← Subgroup.mem_center_iff.mp hz.2 g, mul_assoc]
  · intro hg
    apply Subgroup.mem_centralizer_iff.mpr
    intro b hb
    rw [R.compactCartanSubgroup_zeroCartanSubalgebra hI hell.1.1] at hb
    exact (R.commute_of_mem_cartanSubgroup hconn hell.1.1 hb.1 hg).eq

/-- A compact Cartan normalizer element, viewed in the original Cartan normalizer. -/
def compactCartanNormalizerInclusion : N₀ →* N :=
  Subgroup.inclusion (by
    rw [weylNormalizer, normalizer_compactCartanSubgroup_zeroCartanSubalgebra hI hconn hell]
    exact inf_le_right)

local notation "ιN" => compactCartanNormalizerInclusion hI hconn hell

private def compactCartanNormalizerClass : N₀ →* J :=
  ((πW).comp ιN).codRestrict J fun n =>
    Subgroup.mem_map_of_mem πW ((QuotientGroup.eq_one_iff _).mpr n.2.1)

local notation "toClass" => compactCartanNormalizerClass hI hconn hell

private theorem compactCartanNormalizerClass_surjective : Function.Surjective toClass := by
  rintro ⟨w, hw⟩
  obtain ⟨n, hnH, hn⟩ := hw
  have hnH' : (n : D) ∈ H := (QuotientGroup.eq_one_iff (n : D)).mp hnH
  refine ⟨⟨n, hnH', ?_⟩, Subtype.ext hn⟩
  rw [normalizer_compactCartanSubgroup_zeroCartanSubalgebra hI hconn hell]
  exact n.2

private theorem compactCartanNormalizerClass_ker : (weylConjugation H B₀).ker = (toClass).ker := by
  ext n
  have hn : (n : D) ∈ H := n.2.1
  rw [weylConjugation_ker, Subgroup.mem_subgroupOf, Subgroup.mem_inf,
    centralizer_compactCartanSubgroup_zeroCartanSubalgebra hI hconn hell, and_iff_right hn,
    MonoidHom.mem_ker, ← Subtype.coe_inj]
  have he : ((ιN n : N) : W) = 1 ↔ ιN n ∈ (B).subgroupOf N :=
    QuotientGroup.eq_one_iff _
  exact he.symm

/-- The compact Weyl group of `R.zeroReductive hI` for the contracted elliptic Cartan is
the subgroup of ambient Cartan Weyl classes represented in the identity component. -/
def compactCartanWeylGroupEquivIdentityComponent :
    (R.zeroReductive hI).compactWeylGroup (R.zeroCartanSubalgebra hI 𝔥) ≃* J :=
  (QuotientGroup.quotientMulEquivOfEq (compactCartanNormalizerClass_ker hI hconn hell)).trans
    (QuotientGroup.quotientKerEquivOfSurjective toClass
      (compactCartanNormalizerClass_surjective hI hconn hell))

@[simp]
theorem coe_compactCartanWeylGroupEquivIdentityComponent_mk (n : N₀) :
    (compactCartanWeylGroupEquivIdentityComponent hI hconn hell (QuotientGroup.mk n) : W) =
      (ιN n : W) := rfl

end Langlands.RealReductive.RealReductiveGroup
