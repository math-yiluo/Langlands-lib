import Langlands.Representation.RealReductive.DerivedCompactCartan
import Langlands.Representation.RealReductive.CompactCartanCharacterDataProof

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) [ConnectedSpace G]
open private normalizer_preserves_cartan from
  Langlands.Representation.RealReductive.CompactCartanCharacterDataProof

variable {t : LieSubalgebra ℝ R.lieAlgebra} (h : R.IsCompactCartan t)
local notation "S" => R.derivedReductive
local notation "𝔟" => R.derivedCompactCartan t
local notation "𝔷" => LieAlgebra.center ℝ R.lieAlgebra
local notation "B" => R.compactCartanSubgroup t
local notation "BD" => R.derivedReductive.compactCartanSubgroup 𝔟
local notation "C" => Subgroup.connectedComponentOfOne G
local notation "CD" => Subgroup.connectedComponentOfOne (commutator G)
local notation "N" => weylNormalizer C B
local notation "ND" => weylNormalizer CD BD

include h in
theorem derived_mem_compactCartanSubgroup (d : commutator G) : (d : G) ∈ B ↔ d ∈ BD := by
  have := connectedSpace_commutator (G := G)
  rw [R.mem_compactCartanSubgroup, (S).mem_compactCartanSubgroup,
    connectedComponentOfOne_eq_top, connectedComponentOfOne_eq_top]
  constructor
  · intro hd
    refine ⟨trivial, fun X hx => R.derivedInclusion_injective ?_⟩
    rw [← R.adjoint_derivedInclusion, hd.2 (R.derivedInclusion X) hx]
  · intro hd
    refine ⟨trivial, fun X hx => ?_⟩
    have he := R.adjoint_fixed_lieCenter d (R.derivedProjection_remainder X)
    rw [map_sub, R.adjoint_derivedInclusion, hd.2 (R.derivedProjection X) (R.derivedCompactProjection h ⟨X,hx⟩).2]
      at he
    exact sub_left_inj.mp he

include h in
theorem derived_mul_mem_compactCartanSubgroup (d : commutator G)
    (z : centreIdentityComponent G) : (d : G) * z ∈ B ↔ d ∈ BD := by
  have hz : (z : G) ∈ B := by
    refine ⟨by rw [connectedComponentOfOne_eq_top]; trivial, fun X _ => ?_⟩
    rw [R.adjoint_eq_one_of_mem_center (centreIdentityComponent_le_center z.2)]
    rfl
  rw [Subgroup.mul_mem_cancel_right _ hz, R.derived_mem_compactCartanSubgroup h]

/-- Inclusion of the derived compact Cartan subgroup. -/
def derivedCartanGroupInclusion (h : R.IsCompactCartan t) : BD →* B :=
  ((commutator G).subtype.comp (BD).subtype).codRestrict B fun d =>
    (R.derived_mem_compactCartanSubgroup h d).mpr d.2

include h in
theorem derived_mem_weylNormalizer (d : commutator G) : (d : G) ∈ N ↔ d ∈ ND := by
  have := connectedSpace_commutator (G := G)
  rw [weylNormalizer, weylNormalizer, connectedComponentOfOne_eq_top,
    connectedComponentOfOne_eq_top, top_inf_eq, top_inf_eq, Subgroup.mem_normalizer_iff,
    Subgroup.mem_normalizer_iff]
  constructor
  · intro hd x
    rw [← R.derived_mem_compactCartanSubgroup h, ← R.derived_mem_compactCartanSubgroup h]
    exact hd x
  · intro hd g
    obtain ⟨⟨x,z⟩,rfl⟩ := R.surjective_derivedCentreMultiplication g
    have he : (d : G) * (x * (z : G)) * (d : G)⁻¹ = ((d * x * d⁻¹ : commutator G) : G) * z := by
      change (d : G) * ((x : G) * (z : G)) * (d : G)⁻¹ = (d : G) * x * (d : G)⁻¹ * z
      rw [mul_assoc, mul_assoc, ← Subgroup.mem_center_iff.mp
        (centreIdentityComponent_le_center z.2) (d : G)⁻¹]
      simp only [mul_assoc]
    rw [derivedCentreMultiplication_apply, he, R.derived_mul_mem_compactCartanSubgroup h,
      R.derived_mul_mem_compactCartanSubgroup h]
    exact hd x

/-- Inclusion of normalizers of compact Cartan subgroups. -/
def derivedNormalizerInclusion (h : R.IsCompactCartan t) : ND →* N :=
  ((commutator G).subtype.comp (ND).subtype).codRestrict N fun d =>
    (R.derived_mem_weylNormalizer h d).mpr d.2

local notation "j" => R.derivedNormalizerInclusion h

theorem derivedNormalizerInclusion_mem_ker (n : ND) :
    j n ∈ (weylConjugation C B).ker ↔ n ∈ (weylConjugation CD BD).ker := by
  rw [weylConjugation_ker, weylConjugation_ker, Subgroup.mem_subgroupOf,
    Subgroup.mem_subgroupOf, Subgroup.mem_inf, Subgroup.mem_inf,
    and_iff_right (show (j n : G) ∈ C from (j n).2.1),
    and_iff_right (show (n : commutator G) ∈ CD from n.2.1), Subgroup.mem_centralizer_iff,
    Subgroup.mem_centralizer_iff]
  constructor
  · intro hn x hx
    exact Subtype.ext (hn x ((R.derived_mem_compactCartanSubgroup h x).mpr hx))
  · intro hn g hg
    obtain ⟨⟨x,z⟩,rfl⟩ := R.surjective_derivedCentreMultiplication g
    rw [SetLike.mem_coe, derivedCentreMultiplication_apply,
      R.derived_mul_mem_compactCartanSubgroup h] at hg
    have he : (x : G) * (j n : G) = (j n : G) * x :=
      congrArg (fun y : commutator G => (y : G)) (hn x hg)
    rw [derivedCentreMultiplication_apply, mul_assoc,
      ← Subgroup.mem_center_iff.mp (centreIdentityComponent_le_center z.2) (j n : G),
      ← mul_assoc, he, mul_assoc]

/-- The induced bijection of Weyl quotients. -/
def derivedWeylEquiv : (S).compactWeylGroup 𝔟 ≃ R.compactWeylGroup t := by
  let f := QuotientGroup.map (weylConjugation CD BD).ker (weylConjugation C B).ker j
    (fun n hn => (R.derivedNormalizerInclusion_mem_ker h n).mpr hn)
  apply Equiv.ofBijective f
  constructor
  · intro x y
    refine QuotientGroup.induction_on x fun n => QuotientGroup.induction_on y fun m => ?_
    change QuotientGroup.mk (j n) = (QuotientGroup.mk (j m) : R.compactWeylGroup t) → _
    rw [QuotientGroup.eq, QuotientGroup.eq, ← map_inv, ← map_mul,
      R.derivedNormalizerInclusion_mem_ker h]
    exact id
  · intro x
    refine QuotientGroup.induction_on x fun n => ?_
    obtain ⟨⟨d,z⟩,he⟩ := R.surjective_derivedCentreMultiplication (n : G)
    rw [derivedCentreMultiplication_apply] at he
    have hz := centreIdentityComponent_le_center z.2
    have hd : d ∈ ND := by
      rw [← R.derived_mem_weylNormalizer h]
      refine ⟨by rw [connectedComponentOfOne_eq_top]; trivial, ?_⟩
      change (d : G) ∈ Subgroup.normalizer (B : Set G)
      rw [← Subgroup.mul_mem_cancel_right _ (Subgroup.center_le_normalizer _ hz), he]
      exact n.2.2
    let m : ND := ⟨d,hd⟩
    refine ⟨QuotientGroup.mk m, QuotientGroup.eq.mpr ?_⟩
    change (j m)⁻¹ * n ∈ (weylConjugation C B).ker
    rw [weylConjugation_ker, Subgroup.mem_subgroupOf, Subgroup.mem_inf]
    refine ⟨((j m)⁻¹ * n).2.1, ?_⟩
    change (d : G)⁻¹ * n ∈ Subgroup.centralizer (B : Set G)
    rw [← he, inv_mul_cancel_left, Subgroup.mem_centralizer_iff]
    exact fun g _ => Subgroup.mem_center_iff.mp hz g

theorem derivedWeylEquiv_mk (n : ND) :
    R.derivedWeylEquiv h (QuotientGroup.mk n) = QuotientGroup.mk (j n) := rfl

theorem derivedNormalizer_preserves_cartan (n : ND) :
    (∀ X ∈ t.toSubmodule, R.adjoint (j n : G) X ∈ t.toSubmodule) ∧
      ∀ X ∈ t, R.adjoint (j n : G)⁻¹ X ∈ t :=
  ⟨fun _ hx => normalizer_preserves_cartan R t h (j n).2 hx,
    fun _ hx => normalizer_preserves_cartan R t h ((j n)⁻¹).2 hx⟩

theorem derivedCompact_weylAct (n : ND)
    (hn : ∀ X ∈ 𝔟, (S).adjoint (n : commutator G)⁻¹ X ∈ 𝔟) (lam : t →ₗ[ℝ] ℂ) :
    (R.weylAct t (j n : G) (R.derivedNormalizer_preserves_cartan h n).2 lam).comp
      (R.derivedCompactInclusion t) =
      (S).weylAct 𝔟 (n : commutator G) hn (lam.comp (R.derivedCompactInclusion t)) := by
  ext X
  rw [LinearMap.comp_apply, weylAct_apply, weylAct_apply, LinearMap.comp_apply]
  exact congrArg lam (Subtype.ext (R.adjoint_derivedInclusion (n : commutator G)⁻¹ X))

theorem derivedCompact_weyl_det (n : ND)
    (hn : ∀ X ∈ (𝔟).toSubmodule, (S).adjoint (n : commutator G) X ∈ (𝔟).toSubmodule) :
    LinearMap.det ((R.adjoint (j n : G)).toLinearMap.restrict
      (R.derivedNormalizer_preserves_cartan h n).1) =
      LinearMap.det (((S).adjoint (n : commutator G)).toLinearMap.restrict hn) := by
  let e := R.derivedCompactEquiv h
  let T := ((S).adjoint (n : commutator G)).toLinearMap.restrict hn
  have he : (R.adjoint (j n : G)).toLinearMap.restrict
      (R.derivedNormalizer_preserves_cartan h n).1 =
      (e : 𝔟 × 𝔷 →ₗ[ℝ] t) ∘ₗ (T.prodMap LinearMap.id) ∘ₗ (e.symm : t →ₗ[ℝ] 𝔟 × 𝔷) := by
    refine LinearMap.ext fun Y => ?_
    obtain ⟨⟨X,Z⟩,rfl⟩ := e.surjective Y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearMap.prodMap_apply, LinearMap.id_apply]
    apply Subtype.ext
    change R.adjoint (n : commutator G) (R.derivedInclusion X + Z.val) =
      R.derivedInclusion ((S).adjoint (n : commutator G) X) + Z.val
    rw [map_add, R.adjoint_derivedInclusion, R.adjoint_fixed_lieCenter _ Z.2]
  rw [he, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, mul_one]

end Langlands.RealReductive.RealReductiveGroup
