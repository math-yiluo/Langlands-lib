import Langlands.Group.LeftQuotient
import Mathlib.Topology.Algebra.Group.DiscontinuousSubgroup
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Group

/-! # Discrete actions on homogeneous spaces with compact stabilizer -/

noncomputable section

open Set Topology
open scoped Pointwise

set_option autoImplicit false

namespace Langlands.QuotientIntegration

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (Δ K : Subgroup G)

local notation "X" => G ⧸ K
local notation "Q" => Quotient (MulAction.orbitRel Δ X)
local notation "l" => leftQuotientMap Δ
local notation "r" => (QuotientGroup.mk : G → X)
local notation "q" => (Quotient.mk'' : X → Q)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem rightQuotient_fiber (a : G) : r ⁻¹' {r a} = (a * ·) '' (K : Set G) := by
  ext b
  constructor
  · intro hb
    have hb' : r b = r a := hb
    exact ⟨a⁻¹ * b, QuotientGroup.eq.mp hb'.symm, mul_inv_cancel_left _ _⟩
  · rintro ⟨k, hk, rfl⟩
    exact QuotientGroup.mk_mul_of_mem _ hk

private theorem isProperMap_rightQuotient (hK : IsCompact (K : Set G)) : IsProperMap r := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨QuotientGroup.continuous_mk, QuotientGroup.isClosedMap_coe hK, ?_⟩
  intro x
  induction x using QuotientGroup.induction_on with
  | H a =>
    rw [rightQuotient_fiber]
    exact hK.image (continuous_const.mul continuous_id)

/-- A discrete subgroup acts properly discontinuously on the quotient by a compact subgroup. -/
theorem properlyDiscontinuousSMul_of_isCompact_subgroup [T2Space G] [DiscreteTopology Δ]
    (hK : IsCompact (K : Set G)) : ProperlyDiscontinuousSMul Δ X := by
  apply (Δ.properlyDiscontinuousSMul_iff).mpr
  intro C D hC hD
  let C' := r ⁻¹' C
  let D' := r ⁻¹' D
  have hC' : IsCompact C' := (isProperMap_rightQuotient K hK).isCompact_preimage hC
  have hD' : IsCompact D' := (isProperMap_rightQuotient K hK).isCompact_preimage hD
  have h : ((Δ : Set G) ∩ (D' * (K : Set G) * C'⁻¹)).Finite :=
    ((hD'.mul hK |>.mul hC'.inv).inter_left Subgroup.isClosed_of_discreteTopology).finite
      ((SetLike.isDiscrete_iff_discreteTopology.mpr (inferInstance : DiscreteTopology Δ)).mono
        inter_subset_left)
  apply h.subset
  rintro γ ⟨hγ, x, ⟨y, hy, rfl⟩, hx⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (γ • r a)
  have hk : b⁻¹ * (γ * a) ∈ K := QuotientGroup.eq.mp hb
  have hm : b * (b⁻¹ * (γ * a)) * a⁻¹ = γ := by group
  have hbD : b ∈ D' := show r b ∈ D by rw [hb]; exact hx
  refine ⟨hγ, ?_⟩
  rw [← hm]
  exact Set.mul_mem_mul (Set.mul_mem_mul hbD hk) (Set.inv_mem_inv.mpr (show a ∈ C' from hy))

/-- A discrete torsion-free subgroup gives a covering map on the same homogeneous space. -/
theorem isCoveringMap_homogeneousOrbitProjection [T2Space G] [LocallyCompactSpace G]
    [DiscreteTopology Δ] [IsMulTorsionFree Δ] (hK : IsCompact (K : Set G)) :
    IsCoveringMap q := by
  have : IsClosed (K : Set G) := hK.isClosed
  have := properlyDiscontinuousSMul_of_isCompact_subgroup Δ K hK
  have : IsCancelSMul Δ X := isCancelSMul_iff_eq_one_of_smul_eq.mpr fun γ x hx => by
    have hfin : (MulAction.stabilizer Δ x : Set Δ).Finite :=
      ProperlyDiscontinuousSMul.finite_stabilizer (Γ := Δ) x
    have : Finite (MulAction.stabilizer Δ x) := hfin.to_subtype
    have h1 : IsOfFinOrder (⟨γ, hx⟩ : MulAction.stabilizer Δ x) := isOfFinOrder_of_finite _
    exact (isOfFinOrder_iff_eq_one γ).mp ((MulAction.stabilizer Δ x).subtype.isOfFinOrder h1)
  exact (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
    (G := Δ) (E := X)).isCoveringMap

private def homogeneousOrbitProjection : LeftQuotient Δ → Q :=
  descend Δ (q ∘ r) fun γ _ =>
    Quotient.sound (MulAction.orbitRel_apply.mpr ⟨γ, rfl⟩)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem homogeneousOrbitProjection_eq_iff (a b : G) :
    homogeneousOrbitProjection Δ K (l a) = homogeneousOrbitProjection Δ K (l b) ↔
      ∃ δ : Δ, ∃ k : K, b = δ.val * a * k.val := by
  change q (r a) = q (r b) ↔ _
  constructor
  · intro h
    obtain ⟨δ, hδ⟩ := MulAction.orbitRel_apply.mp (Quotient.exact h.symm)
    change r (δ.val * a) = r b at hδ
    exact ⟨δ, ⟨(δ.val * a)⁻¹ * b, QuotientGroup.eq.mp hδ⟩,
      (mul_inv_cancel_left _ _).symm⟩
  · rintro ⟨δ, k, rfl⟩
    symm
    apply Quotient.sound
    apply MulAction.orbitRel_apply.mpr
    exact ⟨δ, (QuotientGroup.mk_mul_of_mem _ k.property).symm⟩

/-- A compact double quotient by a compact right subgroup gives a compact left quotient. -/
theorem compactSpace_leftQuotient_of_homogeneousOrbit [CompactSpace Q]
    (hK : IsCompact (K : Set G)) : CompactSpace (LeftQuotient Δ) := by
  let f := homogeneousOrbitProjection Δ K
  have hf : Continuous f := Continuous.quotient_lift (continuous_quotient_mk'.comp
    (QuotientGroup.continuous_mk : Continuous r)) _
  have hclosed : IsClosedMap f := by
    intro s hs
    have he : (q ∘ r) ⁻¹' (f '' s) = (l ⁻¹' s) * (K : Set G) := by
      ext b
      constructor
      · rintro ⟨z, hz, he⟩
        obtain ⟨a, rfl⟩ := Quotient.exists_rep z
        obtain ⟨δ, k, rfl⟩ := (homogeneousOrbitProjection_eq_iff Δ K a b).mp he
        have ha : l (δ.val * a) = l a := by
          apply Quotient.sound
          apply QuotientGroup.rightRel_apply.mpr
          rw [show a * (δ.val * a)⁻¹ = δ.val⁻¹ by group]
          exact Δ.inv_mem δ.property
        exact Set.mul_mem_mul (show l (δ.val * a) ∈ s from ha.symm ▸ hz) k.property
      · rintro ⟨a, ha, k, hk, rfl⟩
        refine ⟨l a, ha, (homogeneousOrbitProjection_eq_iff Δ K _ _).mpr ?_⟩
        exact ⟨1, ⟨k, hk⟩, by simp⟩
    have hp : IsQuotientMap (q ∘ r) := isQuotientMap_quotient_mk'.comp
      (QuotientGroup.isQuotientMap_mk K)
    apply hp.isClosed_preimage.mp
    rw [he]
    exact (hs.preimage (leftQuotient_isOpenQuotientMap Δ).continuous).mul_right_of_isCompact hK
  have hfiber (x : Q) : IsCompact (f ⁻¹' {x}) := by
    obtain ⟨y, rfl⟩ := Quotient.exists_rep x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y
    have he : f ⁻¹' {q (r a)} = (fun k : G => l (a * k)) '' (K : Set G) := by
      ext z
      obtain ⟨b, rfl⟩ := Quotient.exists_rep z
      constructor
      · intro hz
        have hz' : f (l a) = f (l b) := (show f (l b) = q (r a) from hz).symm
        obtain ⟨δ, k, rfl⟩ := (homogeneousOrbitProjection_eq_iff Δ K a b).mp hz'
        refine ⟨k, k.property, Quotient.sound ?_⟩
        apply QuotientGroup.rightRel_apply.mpr
        rw [show (δ.val * a * k.val) * (a * k.val)⁻¹ = δ.val by group]
        exact δ.property
      · rintro ⟨k, hk, he⟩
        rw [Set.mem_preimage, Set.mem_singleton_iff, ← he]
        exact ((homogeneousOrbitProjection_eq_iff Δ K a (a * k)).mpr
          ⟨1, ⟨k, hk⟩, by simp⟩).symm
    rw [he]
    exact hK.image ((leftQuotient_isOpenQuotientMap Δ).continuous.comp
      (continuous_const.mul continuous_id))
  have hp := isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hf, hclosed, hfiber⟩
  exact isCompact_univ_iff.mp (by simpa using hp.isCompact_preimage isCompact_univ)

end Langlands.QuotientIntegration
