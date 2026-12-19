import Langlands.Ngo.Counting.ComponentOpen
import Langlands.GroupScheme.IntegralModel.TowerPoints
import Langlands.LocalField.PeriodicExtension

/-! # Fixed kernels on local Picard points over periodic subfields -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Ngo.Counting
universe u v

private theorem iterate_fixed_iff_range {G P A : Type*} [Group G] [Group P]
    (K : Subgroup G) (p : G →* P) (hp : Function.Surjective p) (hker : ∀ a, p a = 1 ↔ a ∈ K)
    (r : G ≃* G) (m : ℕ) (t : P ≃* P) (ht : ∀ a, t (p a) = p (r^[m] a))
    (l : ∀ a ∈ K, ∃ d ∈ K, a * r^[m] d = d)
    (i : A → G) (hi : ∀ a, r^[m] a = a ↔ ∃ b, i b = a) (x : P) :
    t x = x ↔ ∃ b, p (i b) = x := by
  constructor
  · obtain ⟨a, rfl⟩ := hp x
    rw [ht]
    intro ha
    have hk : a⁻¹ * r^[m] a ∈ K := (hker _).mp (by rw [map_mul, map_inv, ha, inv_mul_cancel])
    obtain ⟨d, hd, he⟩ := l _ hk
    have hmul (j : ℕ) : r^[j] (a * d) = r^[j] a * r^[j] d := by
      induction j with
      | zero => rfl
      | succ j ih => simp only [Function.iterate_succ_apply', ih, map_mul]
    have h : r^[m] (a * d) = a * d := by
      rw [mul_assoc] at he
      rw [hmul]
      exact (eq_inv_mul_iff_mul_eq.mp he.symm).symm
    obtain ⟨b, hb⟩ := (hi _).mp h
    exact ⟨b, by rw [hb, map_mul, (hker d).mpr hd, mul_one]⟩
  · rintro ⟨a, rfl⟩
    rw [ht, (hi _).mpr ⟨a, rfl⟩]


variable {F : Type u} [Field F] [ValuativeRel F]
  {J : CommGroupScheme (Spec (CommRingCat.of F))}
  (M N : IntegralModel ↥𝒪[F] F J.toGrp)
  (L : Type u) [Field L] [ValuativeRel L] [Algebra F L] [ValuativeExtension F L]
  (σ : L ≃ₐ[F] L)
  (hσ : ∀ z : L, σ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L))
  (n : ℕ)

local notation "T" => rationalPoints (baseChanged F L J.toGrp)
local notation "ρ" => rationalConjugate F L J.toGrp σ
local notation "s" => picardAut M L σ hσ
local notation "IntPts" => IntegralModel.integralPoints (M.baseChangeValued L)

theorem picardAut_pow_class (a : T) :
    (s ^ n) (picardClass M L a) = picardClass M L (ρ^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', MulAut.mul_apply, ih, picardAut_class, Function.iterate_succ_apply']

variable [IsAffine J.X.left] (E : Type u) [Field E] [Algebra F E] [Algebra E L] [IsScalarTower F E L]
  (hE : ∀ z, (σ ^ n) z = z ↔ z ∈ Set.range (algebraMap E L))
  (hlang : ∀ k ∈ (M.baseChangeValued L).integralPoints,
    ∃ d ∈ (M.baseChangeValued L).integralPoints, k * (rationalConjugate F L J.toGrp σ)^[n] d = d)

local notation "f" => MonoidHom.comp (picardClass M L) (rationalTowerExtend F E L J.toGrp)

include hE hlang in
/-- Lang correction allows a fixed point of the quotient to be represented over `E`. -/
theorem picardAut_pow_fixed_iff (p : PicardPoints M L) :
    (s ^ n) p = p ↔ ∃ a, (f) a = p := by
  exact iterate_fixed_iff_range IntPts (picardClass M L) (picardClass_surjective M L)
    (picardClass_eq_one M L) ρ n (s ^ n) (picardAut_pow_class M L σ hσ n) hlang
    (rationalTowerExtend F E L J.toGrp) (rationalConjugate_iterate_eq_iff F E L J.toGrp σ n hE) p

variable {C : Type v} [Group C] (q : PicardPoints M L →* C)
  (hq : ∀ a, q (picardClass M L a) = 1 ↔ a ∈ (N.baseChangeValued L).integralPoints)

section Tower
variable [ValuativeRel E] [ValuativeExtension F E] [ValuativeExtension E L]
include hE hlang hq

private theorem periodicImage_iff (p : PicardPoints M L) :
    p ∈ (N.baseChangeValued E).integralPoints.map f ↔ q p = 1 ∧ (s ^ n) p = p := by
  have h (a) : q ((f) a) = 1 ↔ a ∈ (N.baseChangeValued E).integralPoints :=
    (hq _).trans (N.mem_integralPoints_rationalTowerExtend_iff E L a)
  have hp := picardAut_pow_fixed_iff M L σ hσ n E hE hlang p
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(h a).mpr ha, hp.mpr ⟨a, rfl⟩⟩
  · rintro ⟨hq', hs⟩
    obtain ⟨a, rfl⟩ := hp.mp hs
    exact ⟨a, (h a).mp hq', rfl⟩

/-- The image of the larger integral model over the periodic subfield
identifies with the fixed kernel on the Picard quotient. -/
def periodicImageEquiv : ((N.baseChangeValued E).integralPoints.map f) ≃ FixedKernel q (s ^ n) :=
  Equiv.subtypeEquivRight (periodicImage_iff M N L σ hσ n E hE hlang q hq)

theorem periodicKernel_index :
    (M.baseChangeValued E).integralPoints.relIndex (N.baseChangeValued E).integralPoints =
      Nat.card (FixedKernel q (s ^ n)) := by
  have he : (M.baseChangeValued E).integralPoints = (f).ker := by
    ext a
    exact ((picardClass_eq_one M L _).trans (M.mem_integralPoints_rationalTowerExtend_iff E L a)).symm
  rw [he, Subgroup.relIndex_ker]
  exact Nat.card_congr (periodicImageEquiv M N L σ hσ n E hE hlang q hq)

end Tower

variable [LocallyOfFiniteType J.X.hom]

include hE hlang hq in
theorem periodicKernel_finite_of_localField [ValuativeRel E] [ValuativeExtension F E]
    [ValuativeExtension E L] [TopologicalSpace E] [IsNonarchimedeanLocalField E] :
    Finite (FixedKernel q (s ^ n)) := by
  have : IsAffine (baseChanged F E J.toGrp).X.left := by
    change IsAffine (pullback J.X.hom (baseMap F E))
    infer_instance
  have : LocallyOfFiniteType (baseChanged F E J.toGrp).X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd J.X.hom (baseMap F E)))
  let : TopologicalSpace (rationalPoints (baseChanged F E J.toGrp)) :=
    rationalPointTopology E (baseChanged F E J.toGrp).X
  have : IsTopologicalGroup (rationalPoints (baseChanged F E J.toGrp)) :=
    rationalPoint_isTopologicalGroup E (baseChanged F E J.toGrp)
  apply Nat.finite_of_card_ne_zero
  rw [← periodicKernel_index M N L σ hσ n E hE hlang q hq]
  have := Haar.finiteIndex_subgroupOf_compact_open (N.baseChangeValued E).integralPoints
    (M.baseChangeValued E).integralPoints (N.baseChangeValued E).isCompact_integralPoints_localField
    (M.baseChangeValued E).isOpen_integralPoints_localField
  exact Subgroup.FiniteIndex.index_ne_zero (H := (M.baseChangeValued E).integralPoints.subgroupOf
    (N.baseChangeValued E).integralPoints)

open Langlands.FieldTheory Langlands.LocalField.FiniteExtension

include hlang hq in
/-- Finiteness in every positive degree for a component map whose kernel is
cut out by a second integral model. -/
theorem periodicKernel_finite [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (hn : 0 < n) (hfixed : ∀ z, σ z = z → z ∈ Set.range (algebraMap F L)) :
    Finite (FixedKernel q (s ^ n)) := by
  let K := FixedBy.intermediateField F L (σ ^ n)
  have : FiniteDimensional F K := (periodicSubfield_finite σ n hfixed hn).1
  let := normedField F K
  let := valuativeRel F K
  have : IsNonarchimedeanLocalField K := isLocalField F K
  have : ValuativeExtension F K := ⟨algebraMap_vle_iff F K⟩
  have : ValuativeExtension K L := periodicValuativeExtension σ n hn hfixed hσ
  have hK (z : L) : (σ ^ n) z = z ↔ z ∈ Set.range (algebraMap K L) := by
    constructor
    · exact fun h => ⟨⟨z, h⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact a.property
  exact periodicKernel_finite_of_localField M N L σ hσ n K hK hlang q hq

end Langlands.Ngo.Counting
