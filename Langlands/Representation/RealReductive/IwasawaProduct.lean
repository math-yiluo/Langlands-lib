import Langlands.Representation.RealReductive.IwasawaFactors
import Langlands.Representation.RealReductive.SplitComponent
import Langlands.Geometry.Manifold.LinearLieGroup.ProductDecomposition

/-! # Global Iwasawa factorization -/

set_option autoImplicit false

noncomputable section

open scoped Pointwise Topology

universe u v

namespace Langlands.RealReductive

open Langlands.LinearLieGroup

namespace RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

variable {a : LieSubalgebra ℝ R.lieAlgebra} (ha : R.IsMaximalAbelianSubspace a) (H : a)
  (hreg : R.IsRestrictedRegular a H)

theorem compactToUnits_range_le : R.compactToUnits.range ≤ R.toUnits.range :=
  fun _ ⟨k, hk⟩ => ⟨(k : G), hk⟩

include hreg in
private theorem exists_iwasawaAN_mul_compact_nhd :
    ∃ O : Set 𝔸, IsOpen O ∧ (1 : 𝔸) ∈ O ∧
      ∀ g ∈ R.toUnits.range, (g : 𝔸) ∈ O →
        g ∈ (R.iwasawaAN ha H : Set 𝔸ˣ) * (R.compactToUnits.range : Set 𝔸ˣ) := by
  let j := R.lieAlgebra.toSubmodule.subtype
  let n := R.iwasawaNilpotentSpace (H : R.lieAlgebra)
  let S := R.iwasawaAN ha H
  let V := (a.toSubmodule ⊔ n).map j
  let W := R.compactLieAlgebra
  have h := R.isCompl_iwasawaSpace_realKAlgebra ha H hreg
  have hV : V ≤ R.lieAlgebra.toSubmodule :=
    fun _ ⟨X, _, hX⟩ => hX ▸ X.property
  have hW : W ≤ R.lieAlgebra.toSubmodule := by
    change R.compactLieAlgebra ≤ _
    rw [R.compactLieAlgebra_eq_map_realKAlgebra]
    exact fun _ ⟨X, _, hX⟩ => hX ▸ X.property
  have hsup : V ⊔ W = R.lieAlgebra.toSubmodule := by
    change (a.toSubmodule ⊔ n).map j ⊔ R.compactLieAlgebra = _
    rw [R.compactLieAlgebra_eq_map_realKAlgebra, ← Submodule.map_sup, h.sup_eq_top,
      Submodule.map_subtype_top]
  have hd : Disjoint V W := by
    change Disjoint V R.compactLieAlgebra
    rw [R.compactLieAlgebra_eq_map_realKAlgebra]
    exact Submodule.disjoint_map Subtype.val_injective h.disjoint
  have hVS : V ≤ lieSubmodule S (R.isClosed_iwasawaAN ha H) := by
    change (a.toSubmodule ⊔ n).map j ≤ _
    rw [Submodule.map_sup]
    refine sup_le ?_ ?_
    · rintro _ ⟨X, hX, rfl⟩
      apply (mem_lieSubmodule (R.isClosed_iwasawaAN ha H)).mpr
      intro t
      exact (show R.iwasawaA ha ≤ S from le_sup_left)
        (R.expUnit_mem_iwasawaA ha (t • (⟨X, hX⟩ : a)))
    · rintro _ ⟨X, hX, rfl⟩
      apply (mem_lieSubmodule (R.isClosed_iwasawaAN ha H)).mpr
      intro t
      exact (show R.iwasawaN H ≤ S from le_sup_right)
        (R.expUnit_mem_iwasawaN ha H (t • (⟨X, hX⟩ : n)))
  obtain ⟨O, α, β, hO, h1, _, _, hαβ, hprod⟩ :=
    R.isExpLieAlgebra.exists_exp_mul_exp hV hW hsup.ge hd
  refine ⟨O, hO, h1, fun g hg hgO => ?_⟩
  refine ⟨expUnit 𝔸 (α g), ?_, expUnit 𝔸 (β g), ?_, Units.ext (hprod g hg hgO)⟩
  · exact (isExpLieAlgebra_of_isClosed S (R.isClosed_iwasawaAN ha H)).expUnit_mem _
      (hVS (hαβ g).1)
  · exact (isExpLieAlgebra_of_isClosed _ R.isClosed_compactToUnits_range).expUnit_mem _
      (hαβ g).2

include hreg in
/-- The realized group is the product of `AN` with the realized compact subgroup. -/
theorem exists_iwasawaAN_mul_compact {g : 𝔸ˣ} (hg : g ∈ R.toUnits.range) :
    ∃ s ∈ R.iwasawaAN ha H, ∃ k ∈ R.compactToUnits.range, s * k = g := by
  let S := R.iwasawaAN ha H
  let K := R.compactToUnits.range
  let C := (R.toUnits : G → 𝔸ˣ) ⁻¹' ((S : Set 𝔸ˣ) * (K : Set 𝔸ˣ))
  have hK : IsCompact (K : Set 𝔸ˣ) := by
    let : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
    exact isCompact_range R.isClosedEmbedding_compactToUnits.continuous
  have hClosed : IsClosed C :=
    ((R.isClosed_iwasawaAN ha H).mul_right_of_isCompact hK).preimage R.isEmbedding.continuous
  obtain ⟨O, hO, h1, hlocal⟩ := R.exists_iwasawaAN_mul_compact_nhd ha H hreg
  have hOpen : IsOpen C := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨s, hs, k, hk, hsk⟩
    let L : G → 𝔸ˣ := fun z => s⁻¹ * R.toUnits z * k⁻¹
    have hL : Continuous L := (continuous_const.mul R.isEmbedding.continuous).mul continuous_const
    have hx : (L x : 𝔸) ∈ O := by
      change ((s⁻¹ * R.toUnits x * k⁻¹ : 𝔸ˣ) : 𝔸) ∈ O
      rw [← hsk, inv_mul_cancel_left, mul_inv_cancel, Units.val_one]
      exact h1
    filter_upwards [(hO.preimage (Units.continuous_val.comp hL)).mem_nhds hx] with z hz
    have hzL : L z ∈ R.toUnits.range :=
      R.toUnits.range.mul_mem
        (R.toUnits.range.mul_mem (R.toUnits.range.inv_mem (R.iwasawaAN_le_range ha H hs))
          ⟨z, rfl⟩) (R.toUnits.range.inv_mem (R.compactToUnits_range_le hk))
    obtain ⟨p, hp, q, hq, hpq⟩ := hlocal (L z) hzL hz
    refine ⟨s * p, S.mul_mem hs hp, q * k, K.mul_mem hq hk, ?_⟩
    change p * q = L z at hpq
    change (s * p) * (q * k) = R.toUnits z
    rw [mul_assoc, ← mul_assoc p, hpq]
    simp [L, mul_assoc]
  have hexp (X : R.lieAlgebra) : R.exp X ∈ C := by
    let f : ℝ → G := fun t => R.exp (t • X)
    have hf : Continuous f := R.continuous_exp.comp (continuous_id.smul continuous_const)
    have h0 : 0 ∈ f ⁻¹' C := by
      change R.toUnits (R.exp ((0 : ℝ) • X)) ∈ (S : Set 𝔸ˣ) * (K : Set 𝔸ˣ)
      rw [zero_smul, R.exp_zero, map_one]
      exact ⟨1, S.one_mem, 1, K.one_mem, one_mul 1⟩
    have hall : f ⁻¹' C = Set.univ :=
      IsClopen.eq_univ ⟨hClosed.preimage hf, hOpen.preimage hf⟩ ⟨0, h0⟩
    have hmem : (1 : ℝ) ∈ f ⁻¹' C := hall ▸ Set.mem_univ _
    change R.exp ((1 : ℝ) • X) ∈ C at hmem
    rwa [one_smul] at hmem
  obtain ⟨x, rfl⟩ := hg
  obtain ⟨⟨Φ, hΦ⟩, _⟩ := cartanDecomposition 𝔸 G R
  obtain ⟨⟨k, X⟩, h⟩ := Φ.surjective x⁻¹
  rw [hΦ] at h
  change (k : G) * R.exp (X : R.lieAlgebra) = x⁻¹ at h
  have hx : x = R.exp (-(X : R.lieAlgebra)) * ((k⁻¹ : R.maximalCompact) : G) := by
    rw [R.exp_neg, Subgroup.coe_inv, ← mul_inv_rev, h, inv_inv]
  obtain ⟨s, hs, k', hk', hsk⟩ := hexp (-(X : R.lieAlgebra))
  refine ⟨s, hs, k' * R.compactToUnits k⁻¹, K.mul_mem hk' ⟨k⁻¹, rfl⟩, ?_⟩
  change s * k' = R.toUnits (R.exp (-(X : R.lieAlgebra))) at hsk
  change s * (k' * R.compactToUnits k⁻¹) = R.toUnits x
  rw [← mul_assoc, hsk, hx, map_mul, R.compactToUnits_apply]

include ha hreg in
/-- Iwasawa multiplication in the specified exponential coordinates is bijective. -/
theorem bijective_iwasawaMap : Function.Bijective (R.iwasawaMap a H) := by
  let n := R.iwasawaNilpotentSpace (H : R.lieAlgebra)
  let A := R.iwasawaA ha
  let N := R.iwasawaN H
  let S := R.iwasawaAN ha H
  let K := R.compactToUnits.range
  constructor
  · rintro ⟨X, Y, k⟩ ⟨X', Y', k'⟩ h
    let p (U : a) : A := ⟨expUnit 𝔸 ((U : R.lieAlgebra) : 𝔸), R.expUnit_mem_iwasawaA ha U⟩
    let r (V : n) : N := ⟨expUnit 𝔸 ((V : R.lieAlgebra) : 𝔸), R.expUnit_mem_iwasawaN ha H V⟩
    let q (U : a) (V : n) : S := ⟨(p U : 𝔸ˣ) * (r V : 𝔸ˣ),
      S.mul_mem ((show A ≤ S from le_sup_left) (p U).property)
        ((show N ≤ S from le_sup_right) (r V).property)⟩
    let l (c : R.maximalCompact) : K := ⟨R.compactToUnits c, ⟨c, rfl⟩⟩
    have hq : (q X Y, l k) = (q X' Y', l k') := by
      apply Subgroup.mul_injective_of_disjoint (R.disjoint_iwasawaAN_compact ha H)
      simpa only [iwasawaMap, map_mul, R.toUnits_exp, q, p, r, l, R.compactToUnits_apply]
        using congrArg R.toUnits h
    have hp : (p X, r Y) = (p X', r Y') := by
      apply Subgroup.mul_injective_of_disjoint (R.disjoint_iwasawaA_iwasawaN ha H)
      exact congrArg (fun z : S × K => (z.1 : 𝔸ˣ)) hq
    refine Prod.ext (R.injective_expUnit_iwasawaA ha (congrArg (fun z : A × N => (z.1 : 𝔸ˣ)) hp))
      (Prod.ext ?_ ?_)
    · exact Subtype.ext (Subtype.ext ((R.bijOn_expUnit_iwasawaN ha H).injOn
        ⟨(Y : R.lieAlgebra), Y.property, rfl⟩ ⟨(Y' : R.lieAlgebra), Y'.property, rfl⟩
        (congrArg (fun z : A × N => (z.2 : 𝔸ˣ)) hp)))
    · exact Subtype.ext (R.isEmbedding.injective (congrArg (fun z : S × K => (z.2 : 𝔸ˣ)) hq))
  · intro g
    obtain ⟨s, hs, k, ⟨c, rfl⟩, hk⟩ := R.exists_iwasawaAN_mul_compact ha H hreg ⟨g, rfl⟩
    change s ∈ (S : Set 𝔸ˣ) at hs
    rw [R.coe_iwasawaAN] at hs
    obtain ⟨p, ⟨X, rfl⟩, r, hr, rfl⟩ := hs
    obtain ⟨_, ⟨Y, hY, rfl⟩, rfl⟩ := (R.bijOn_expUnit_iwasawaN ha H).surjOn hr
    refine ⟨(X, ⟨Y, hY⟩, c), R.isEmbedding.injective ?_⟩
    rw [iwasawaMap, map_mul, map_mul, R.toUnits_exp, R.toUnits_exp]
    exact hk

end RealReductiveGroup

end Langlands.RealReductive
