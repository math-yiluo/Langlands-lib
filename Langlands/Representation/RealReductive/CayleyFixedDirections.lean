import Langlands.Representation.RealReductive.CayleyCartanComponents
import Langlands.Representation.RealReductive.EllipticCartanCentralProduct
import Langlands.Representation.RealReductive.HullTorusCentralizerProof

/-! # The kernel of the action on the transformed compact directions -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.ParabolicPair
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {n : ℕ} (P : ParabolicPair R)
set_option maxHeartbeats 3000000
local notation "M" => P.zeroLeviSubgroup
local notation "W" => (Subgroup.connectedComponentOfOne M ⊔ Subgroup.center M : Subgroup M)

/-- Detect the center of the zero Levi by applying the adjoint criterion
in the full Levi, where the real-points density hypothesis holds. -/
theorem mem_center_of_zeroLevi_adjoint_eq_one (hR : R.IsConnectedRealPoints) {g : M}
    (hg : P.zeroLevi.adjoint g = 1) : g ∈ Subgroup.center M := by
  let i := Subgroup.inclusion P.zeroLeviSubgroup_le_leviSubgroup
  have h : P.leviGroup.adjoint (i g) = 1 := by
    ext1 X
    obtain ⟨Y,hY,Z,hZ,rfl⟩ := Submodule.mem_sup.mp
      (P.isCompl_leviZeroLie_leviSplitLie.sup_eq_top.ge (show X ∈ (⊤ : Submodule ℝ P.leviGroup.lieAlgebra) from trivial))
    have he : P.leviGroup.adjoint (i g) Y = Y := by
      apply Subtype.ext
      have hx := DFunLike.congr_fun hg (⟨Y,hY⟩ : P.zeroLevi.lieAlgebra)
      exact congrArg (fun Z : P.zeroLevi.lieAlgebra => (Z : A)) hx
    rw [map_add,he,P.leviGroup_adjoint_of_mem_leviSplitLie _ hZ]
    rfl
  have hc := (P.leviGroup.adjoint_eq_one_iff_mem_center_of_connectedRealPoints
    (P.leviGroup_isConnectedRealPoints hullTorusCentralizer hR) _).mp h
  exact Subgroup.mem_center_iff.mpr fun x => Subtype.ext
    (congrArg (fun y : P.leviSubgroup => (y : G)) (Subgroup.mem_center_iff.mp hc (i x)))

/-- The centralizer of a compact Cartan of the connected zero Levi is
contained in the product of the identity component and the center. -/
theorem mem_sup_center_of_fixed_compactCartan (hR : R.IsConnectedRealPoints)
    {t : LieSubalgebra ℝ P.zeroLevi.identityComponent.lieAlgebra}
    (ht : P.zeroLevi.identityComponent.IsCompactCartan t) (g : M)
    (hg : ∀ X : t, P.zeroLevi.ad g ((X : P.zeroLevi.identityComponent.lieAlgebra) : A) =
      (X : P.zeroLevi.identityComponent.lieAlgebra)) : g ∈ W := by
  let S := P.zeroLevi
  let s := t.map S.identityComponentLieAlgEquiv.toLieHom
  have hs : S.IsCompactCartan s := by
    let : t.IsCartanSubalgebra := ht.1
    refine ⟨LieSubalgebra.isCartanSubalgebra_map S.identityComponentLieAlgEquiv t,?_⟩
    rintro _ ⟨X,hX,rfl⟩
    exact S.mem_realKAlgebra.mpr (S.identityComponent.mem_realKAlgebra.mp (ht.2 hX))
  let z : S.zeroGroup := ⟨g,by rw [show S.zeroGroup = ⊤ from P.zeroLevi_zeroGroup_eq_top]; trivial⟩
  have hz : z ∈ S.cartanSubgroup s := by
    rintro _ ⟨X,hX,rfl⟩
    apply Subtype.ext
    rw [coe_adjoint_apply,← S.ad_apply]
    exact hg ⟨X,hX⟩
  have hI := P.zeroLevi_isInnerType (P.leviGroup_isInnerType adjointTorusCentralizerStatement
    (connectedRealPointsInnerType _ _ R hR))
  obtain ⟨X,hX⟩ := exists_cartanExponential_adjoint_eq_of_isEllipticCartan hI hs.isEllipticCartan ⟨z,hz⟩
  let c := cartanExponential hs.isEllipticCartan.1 X
  let y : M := c.val.val
  have hy : y ∈ Subgroup.connectedComponentOfOne M :=
    (continuous_subtype_val.comp continuous_subtype_val).mapsTo_connectedComponent
      (1 : S.cartanSubgroup s) (cartanExponential_mem_connectedComponentOfOne hs.isEllipticCartan.1 X)
  refine Subgroup.mem_sup_of_normal_right.mpr ⟨y,hy,y⁻¹ * g,?_,mul_inv_cancel_left _ _⟩
  apply P.mem_center_of_zeroLevi_adjoint_eq_one hR
  rw [map_mul,map_inv,show S.adjoint y = S.adjoint g from hX, inv_mul_cancel]

namespace RelativeCorootFamily
variable {P} {S : ParabolicPair R} (F : S.RelativeCorootFamily n)

/-- Fixing the common kernel and all compact directions on the original Cartan data. -/
def FixesDirections (g : G) : Prop :=
  (∀ Z : F.h, (∀ j, (F.α j Z).re = 0) → R.ad g ((Z : R.lieAlgebra) : A) = (Z : R.lieAlgebra)) ∧
  ∀ j, R.ad g ((F.C j).compactDirection : A) = ((F.C j).compactDirection : A)

theorem mem_sup_center_of_fixesDirections (P : ParabolicPair R) (hp : S.IsCorootCoarsening F.hS F.α P)
    (hR : R.IsConnectedRealPoints) (g : P.zeroLeviSubgroup) (hg : F.FixesDirections g) :
    g ∈ (Subgroup.connectedComponentOfOne P.zeroLeviSubgroup ⊔ Subgroup.center P.zeroLeviSubgroup :
      Subgroup P.zeroLeviSubgroup) := by
  let D := F.innerFamily P hp
  obtain ⟨t,ht⟩ := D.exists_transformedCartan
  apply P.mem_sup_center_of_fixed_compactCartan hR ht.1 g
  intro Y
  obtain ⟨Z,hZ,r,he⟩ := (ht.2 _).mp Y.property
  let L := P.zeroLevi.identityComponent.lieAlgebra
  have hY : ((Y : L) : A) = ((Z : L) : A) + ∑ j, r j • ((D.C j).compactDirection : A) := by
    have e := congrArg L.toSubmodule.subtype he
    simp only [map_add,map_sum,map_smul] at e
    exact e
  have hz : P.zeroLevi.ad g ((Z : L) : A) = (Z : L) := hg.1 (P.partialLeviCartanInclusion F.h Z) hZ
  have hd (j) : P.zeroLevi.ad g ((D.C j).compactDirection : A) = (D.C j).compactDirection := hg.2 j
  rw [hY,map_add,hz,map_sum]
  simp_rw [map_smul,hd]

end RelativeCorootFamily
end Langlands.RealReductive.ParabolicPair
