import Langlands.Representation.RealReductive.CartanLeviRoots
import Langlands.Representation.RealReductive.ParabolicZeroLeviSlice
import Langlands.Representation.RealReductive.RhoCoverWeylTranslate

/-! # The compact Levi Cartan normalizer in the attaching Cartan -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

variable (hLie : ZeroLeviLieAlgebraStatement.{u, v}) (h𝔥 : R.IsThetaStableCartan 𝔥)
  (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)

local notation "𝔟" => P.zeroLeviCartan hLie 𝔥
local notation "NM" => Subgroup.normalizer (P.zeroLevi.cartanSubgroup 𝔟 : Set P.zeroLevi.zeroGroup)
local notation "NG" => Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)
local notation "ι" => P.zeroLeviCartanInclusion hLie h𝔥 hSplit

private theorem adjoint_zeroLeviLieInclusion (m : P.zeroLeviSubgroup)
    (X : P.zeroLevi.lieAlgebra) :
    R.adjoint (m : G) (P.zeroLeviLieHomInclusion hLie X) =
      P.zeroLeviLieHomInclusion hLie (P.zeroLevi.adjoint m X) := by
  apply Subtype.ext
  simp only [RealReductiveGroup.coe_adjoint_apply, coe_zeroLeviLieInclusion,
    zeroLevi_toUnits_apply]

include hSplit in
/-- Levi elements fix the split Lie part of the attaching Cartan. -/
theorem adjoint_eq_of_cartan_split (m : P.leviSubgroup) (A : 𝔥)
    (hA : (A : R.lieAlgebra) ∈ R.pSpace) :
    R.adjoint (m : G) (A : R.lieAlgebra) = (A : R.lieAlgebra) := by
  apply Subtype.ext
  simp only [R.coe_adjoint_apply, ← R.ad_apply]
  exact P.mem_leviSubgroup.mp m.property _ (hSplit ▸ ⟨A, ⟨A.property, hA⟩, rfl⟩)

variable (hM : P.zeroLevi.IsInnerType) (hI : R.IsInnerType)

local notation "h𝔟" => RealReductiveGroup.IsCompactCartan.isThetaStableCartan P.zeroLevi
  (P.zeroLeviCartan_isCompactCartan hLie h𝔥 hSplit)

include h𝔥 hSplit hM in
private theorem adjoint_mem_cartan_of_zeroLeviNormalizer (n : NM) (Y : 𝔥) :
    R.adjoint (n : G) (Y : R.lieAlgebra) ∈ 𝔥 := by
  obtain ⟨K, A, hK, hA, rfl⟩ := RealReductiveGroup.exists_cartan_compact_add_split h𝔥 Y
  obtain ⟨X, rfl⟩ := P.exists_zeroLeviCartanInclusion_eq hLie h𝔥 hSplit K hK
  have hn := RealReductiveGroup.conjSubalgebra_eq_of_mem_normalizer hM h𝔟 n.property
  let Z : 𝔟 := ⟨P.zeroLevi.adjoint (n : P.zeroLeviSubgroup) (X : P.zeroLevi.lieAlgebra),
    RealReductiveGroup.adjoint_mem_of_conjSubalgebra_eq hn X.property⟩
  have hm : (n : G) ∈ P.leviSubgroup := ((n : P.zeroLeviSubgroup).property).1
  have hK' : R.adjoint (n : G) (ι X : R.lieAlgebra) = (ι Z : R.lieAlgebra) :=
    P.adjoint_zeroLeviLieInclusion hLie n X
  change R.adjoint (n : G) ((ι X : R.lieAlgebra) + (A : R.lieAlgebra)) ∈ 𝔥
  rw [map_add, hK', P.adjoint_eq_of_cartan_split hSplit ⟨n, hm⟩ A hA]
  exact 𝔥.add_mem (ι Z).property A.property

/-- Inclusion of the compact Levi Cartan normalizer into the attaching
Cartan normalizer. -/
def zeroLeviCartanNormalizer : NM →* NG where
  toFun n := by
    let m : R.zeroGroup := ⟨n, P.zeroLeviSubgroup_le_zeroGroup (n : P.zeroLeviSubgroup).property⟩
    refine ⟨m, (R.mem_cartanNormalizer_iff hI h𝔥.1
      (fun _ hX _ hY => R.commute_of_mem_cartan h𝔥.1 hX hY) m).mpr ?_⟩
    apply le_antisymm
    · rintro _ ⟨Y, hY, rfl⟩
      exact P.adjoint_mem_cartan_of_zeroLeviNormalizer hLie h𝔥 hSplit hM n ⟨Y, hY⟩
    · intro Y hY
      refine ⟨R.adjoint (n⁻¹ : NM) Y,
        P.adjoint_mem_cartan_of_zeroLeviNormalizer hLie h𝔥 hSplit hM n⁻¹ ⟨Y, hY⟩, ?_⟩
      change R.adjoint (n : G) (R.adjoint (n : G)⁻¹ Y) = Y
      rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl
  map_one' := Subtype.ext (Subtype.ext rfl)
  map_mul' _ _ := Subtype.ext (Subtype.ext rfl)

@[simp] theorem coe_zeroLeviCartanNormalizer (n : NM) :
    (P.zeroLeviCartanNormalizer hLie h𝔥 hSplit hM hI n : G) = (n : G) :=
  rfl

/-- Restriction to the compact Levi Cartan commutes with Weyl transport. -/
theorem normalizerTransport_comp_zeroLeviCartanInclusion (n : NM) (α : 𝔥 →ₗ[ℝ] ℂ) :
    (R.normalizerTransport hI h𝔥 (P.zeroLeviCartanNormalizer hLie h𝔥 hSplit hM hI n) α).comp ι =
      P.zeroLevi.normalizerTransport hM h𝔟 n (α.comp ι) := by
  ext X
  simp only [LinearMap.comp_apply, RealReductiveGroup.normalizerTransport,
    RealReductiveGroup.cartanRootTransport_apply]
  congr 1
  apply Subtype.ext
  simp only [RealReductiveGroup.coe_cartanAdjointInv, coe_zeroLeviCartanInclusion,
    coe_zeroLeviCartanNormalizer]
  exact P.adjoint_zeroLeviLieInclusion hLie (n : P.zeroLeviSubgroup)⁻¹ X

end Langlands.RealReductive.ParabolicPair
