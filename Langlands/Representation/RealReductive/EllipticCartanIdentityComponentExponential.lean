import Langlands.Representation.RealReductive.CartanZeroCoverParameter
import Langlands.Representation.RealReductive.DiscreteSeriesIdentityComponentConstituent
import Langlands.Representation.RealReductive.EllipticCartanConnectedFormulaExtension
import Langlands.Representation.RealReductive.EllipticCartanSubgroupExpProof
import Langlands.Representation.RealReductive.FullSliceRegularCharacter

/-! # Exponentials in the identity component of an elliptic Cartan -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}

/-- Every point of an elliptic Cartan in the identity component of the norm-one group is an
exponential of the Cartan in the norm-one Lie algebra. -/
theorem exists_cartanZeroExpToSubgroup_of_mem_zeroGroupIdentityComponent
    (hc : R.IsConnectedRealPoints) (hI : R.IsInnerType) (hell : R.IsEllipticCartan h)
    (b : R.cartanSubgroup h) (hb : (b : R.zeroGroup) ∈ Subgroup.connectedComponentOfOne R.zeroGroup) :
    ∃ Y : R.cartanZeroLieAlgebra h, R.cartanZeroExpToSubgroup hc hell.1.1 Y = b := by
  let R₀ := R.zeroReductive hI
  let S := R₀.identityComponent
  let t := R.zeroCartanSubalgebra hI h
  let t₁ := R₀.identityComponentCartan t
  let b₁ : Subgroup.connectedComponentOfOne R.zeroGroup := ⟨b, hb⟩
  have hb₁ : b₁ ∈ S.compactCartanSubgroup t₁ := by
    change b₁ ∈ R₀.identityComponent.compactCartanSubgroup (R₀.identityComponentCartan t)
    rw [R₀.compactCartanSubgroup_identityComponentCartan, Subgroup.mem_subgroupOf]
    change (b : R.zeroGroup) ∈ (R.zeroReductive hI).compactCartanSubgroup (R.zeroCartanSubalgebra hI h)
    rw [R.compactCartanSubgroup_zeroCartanSubalgebra hI hell.1.1, Subgroup.mem_inf]
    exact ⟨b.2, hb⟩
  let e := S.fullSliceEquiv (R.zeroGroup_identityComponent_zeroReductive hI)
  let b₂ := e.symm b₁
  have hb₂ : b₂ ∈ S.cartanSubgroup t₁ :=
    S.mem_cartanSubgroup.mpr (S.mem_compactCartanSubgroup.mp hb₁).2
  let : ConnectedSpace (Subgroup.connectedComponentOfOne R.zeroGroup) :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have hconn : ConnectedSpace S.zeroGroup := e.symm.surjective.connectedSpace e.symm.continuous
  have ht₁ : S.IsCompactCartan t₁ :=
    R₀.isCompactCartan_identityComponentCartan t (R.isCompactCartan_zeroCartanSubalgebra hI hell)
  obtain ⟨X, hX⟩ := ellipticCartanSubgroupExp S hconn t₁ ht₁.isEllipticCartan b₂ hb₂
  let Y := R₀.cartanEquivFromIdentityComponent t (S.cartanZeroToCartan t₁ X)
  refine ⟨R.zeroCartanToCartanZeroLieAlgebra hI h Y, Subtype.ext ?_⟩
  change R.cartanZeroExp h (R.zeroCartanToCartanZeroLieAlgebra hI h Y) = (b : R.zeroGroup)
  rw [R.cartanZeroExp_zeroCartanToCartanZeroLieAlgebra]
  calc
    R₀.exp Y.val = (S.exp (S.cartanZeroToCartan t₁ X : S.lieAlgebra) : R.zeroGroup) :=
      (R₀.coe_identityComponent_exp _).symm
    _ = ((S.cartanZeroExp t₁ X : S.zeroGroup) : Subgroup.connectedComponentOfOne R.zeroGroup).val :=
      congrArg Subtype.val (S.coe_cartanZeroExp X).symm
    _ = (b : R.zeroGroup) :=
      congrArg (fun z : S.zeroGroup => ((z : Subgroup.connectedComponentOfOne R.zeroGroup) :
        R.zeroGroup)) hX

/-- On an elliptic Cartan, the cover above the Cartan identity component equals the
cover above its intersection with the norm-one group's identity component. -/
theorem rhoCoverOnCartanIdentityComponent_eq (hc : R.IsConnectedRealPoints) (hI : R.IsInnerType)
    (hell : R.IsEllipticCartan h) (P : Finset (h →ₗ[ℝ] ℂ)) :
    R.rhoCoverOnCartanIdentityComponent h P = rhoCoverOnIdentityComponent R h P := by
  ext x
  constructor
  · intro hx
    exact ((rhoCoverCartanComponentInclusion (R := R) (𝔥 := h) (P := P)) ⟨x, hx⟩).2
  · intro hx
    change (R.rhoCoverProjection h P x : R.zeroGroup) ∈
      Subgroup.connectedComponentOfOne R.zeroGroup at hx
    change R.rhoCoverProjection h P x ∈ connectedComponent (1 : R.cartanSubgroup h)
    rw [← R.range_cartanZeroExpToSubgroup hc hell.1.1]
    exact exists_cartanZeroExpToSubgroup_of_mem_zeroGroupIdentityComponent hc hI hell _ hx

/-- The two restrictions of the cover of an elliptic Cartan are canonically isomorphic. -/
def rhoCoverCartanComponentEquiv (hc : R.IsConnectedRealPoints) (hI : R.IsInnerType)
    (hell : R.IsEllipticCartan h) (P : Finset (h →ₗ[ℝ] ℂ)) :
    R.rhoCoverOnCartanIdentityComponent h P ≃ₜ* rhoCoverOnIdentityComponent R h P where
  toMulEquiv := MulEquiv.subgroupCongr (R.rhoCoverOnCartanIdentityComponent_eq hc hI hell P)
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

end Langlands.RealReductive.RealReductiveGroup
