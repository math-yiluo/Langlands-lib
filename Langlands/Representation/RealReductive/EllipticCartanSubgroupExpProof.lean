import Langlands.Geometry.Manifold.LinearLieGroup.CompactMaximalTorus
import Langlands.Representation.RealReductive.CartanDecompositionProof
import Langlands.Representation.RealReductive.CartanSubgroupNormalizer
import Langlands.Representation.RealReductive.CartanSubgroupPolar
import Langlands.Representation.RealReductive.CartanWeylSubgroup
import Langlands.Representation.RealReductive.DiscreteSeriesCartanParameterReductionStatement
import Langlands.Representation.RealReductive.EllipticCartanZeroGroup
import Langlands.Representation.RealReductive.IwasawaLieAlgebra

/-!
# An elliptic Cartan subgroup of a connected `⁰G` is the image of the exponential map

This module proves `EllipticCartanSubgroupExpStatement`. The maximal compact subgroup `K` is
connected when `⁰G` is (Cartan decomposition), the symmetrized trace form of `†` is an invariant
positive form for `K`, and `𝔱 = 𝔥 ∩ 𝔨` is a maximal commutative subspace of `𝔨`. An element `b` of
the Cartan subgroup is `t exp X` with `t ∈ B ∩ K` and `X ∈ 𝔥 ∩ 𝔭 ∩ ⁰𝔤`; as `t` commutes with `𝔱`,
`t = exp Y` with `Y ∈ 𝔱` (`exists_mem_expUnit_eq_of_commute`), and `b = exp (Y + X)`.
-/

noncomputable section

set_option autoImplicit false

open Langlands.LinearLieGroup

universe u v

namespace Langlands.RealReductive

namespace RealReductiveGroup

open private zeroRangeEquiv zeroExpStructure from Langlands.Representation.RealReductive.Schwartz
open private mem_of_commute_cartanSubalgebra from
  Langlands.Representation.RealReductive.CartanSubgroupNormalizer

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- The symmetrized trace form of the Cartan involution `†` is an invariant positive form for the
realization of the maximal compact subgroup `K` in `𝔸ˣ`: `u† = u⁻¹` for `u ∈ K` and `Z† = -Z` for
`Z` in the Lie algebra of `K`. -/
theorem isInvariantPositiveForm_compactToUnits_range :
    IsInvariantPositiveForm R.compactToUnits.range (involutionTraceForm R.dagger) where
  symm := involutionTraceForm_comm R.dagger
  pos _ hX := involutionTraceForm_self_pos R.dagger_isPositive hX
  conj u hu X Y := by
    have hd : R.dagger (u : 𝔸) = ((u⁻¹ : 𝔸ˣ) : 𝔸) := (R.mem_compactToUnits_range_iff.mp hu).2
    have hd' : R.dagger ((u⁻¹ : 𝔸ˣ) : 𝔸) = (u : 𝔸) := by rw [← hd, R.dagger.apply_apply]
    rw [mul_assoc, involutionTraceForm_mul_left, hd, ← mul_assoc, ← mul_assoc,
      Units.inv_mul, one_mul, involutionTraceForm_mul_right, hd', mul_assoc, Units.inv_mul,
      mul_one]
  skew Z hZ X Y := by
    have hZ' : Z ∈ R.compactLieAlgebra := hZ
    rw [compactLieAlgebra_eq_map_realKAlgebra] at hZ'
    obtain ⟨Z', hZ'k, rfl⟩ := hZ'
    have hd : R.dagger (Z' : 𝔸) = -(Z' : 𝔸) := R.mem_realKAlgebra.mp hZ'k
    simp only [Submodule.coe_subtype]
    rw [map_sub, LinearMap.sub_apply, involutionTraceForm_mul_left, involutionTraceForm_mul_right,
      hd]
    simp only [neg_mul, mul_neg, map_neg, map_sub]
    abel

/-- The realization of the maximal compact subgroup in `𝔸ˣ` is compact. -/
theorem isCompact_compactToUnits_range : IsCompact (R.compactToUnits.range : Set 𝔸ˣ) := by
  have : CompactSpace R.maximalCompact :=
    isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  rw [MonoidHom.coe_range]
  exact isCompact_range R.isClosedEmbedding_compactToUnits.continuous

/-- If `⁰G` is connected, so is the maximal compact subgroup `K`: the first component of the
inverse of the Cartan decomposition `K × 𝔭 ≃ G` maps `⁰G ⊇ K` continuously onto `K`. -/
theorem isConnected_compactToUnits_range [ConnectedSpace R.zeroGroup] :
    IsConnected (R.compactToUnits.range : Set 𝔸ˣ) := by
  obtain ⟨Φ, hΦ⟩ := (cartanDecomposition 𝔸 G R).1
  let r : R.zeroGroup → R.maximalCompact := fun g => (Φ.symm (g : G)).1
  have hr : Continuous r := continuous_fst.comp (Φ.symm.continuous.comp continuous_subtype_val)
  have hrs : Function.Surjective r := by
    intro k
    refine ⟨⟨k, R.maximalCompact_le_zeroGroup k.2⟩, ?_⟩
    have hk : Φ (k, 0) = (k : G) := by
      rw [hΦ, cartanMap_apply, ZeroMemClass.coe_zero, exp_zero, mul_one]
    change (Φ.symm (k : G)).1 = k
    rw [← hk, Φ.symm_apply_apply]
  have : ConnectedSpace R.maximalCompact := hrs.connectedSpace hr
  rw [MonoidHom.coe_range]
  exact isConnected_range R.isClosedEmbedding_compactToUnits.continuous

variable {R}

/-- For an elliptic Cartan subalgebra `𝔥`, `𝔱 = 𝔥 ∩ 𝔨` is a maximal commutative subspace of the
Lie algebra of `K`. An element `X ∈ 𝔨` commuting with `𝔱` commutes with `𝔥 = 𝔱 + (𝔥 ∩ 𝔭)`, since
`𝔥 ∩ 𝔭 = 𝔞_G` is central, so lies in `𝔥`, a Cartan subalgebra being its own normalizer. -/
theorem isMaximalCommutative_inf_realKAlgebra {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
    (h𝔥 : R.IsEllipticCartan 𝔥) :
    IsMaximalCommutative R.compactLieAlgebra
      ((𝔥.toSubmodule ⊓ R.realKAlgebra.toSubmodule).map R.lieAlgebra.toSubmodule.subtype) where
  le := by
    rw [compactLieAlgebra_eq_map_realKAlgebra]
    exact Submodule.map_mono inf_le_right
  commute := by
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
    exact R.commute_of_mem_thetaStableCartan h𝔥.1 hX.1 hY.1
  maximal := by
    intro X hX hc
    rw [compactLieAlgebra_eq_map_realKAlgebra] at hX
    obtain ⟨X', hX'k, rfl⟩ := hX
    refine ⟨X', ⟨?_, hX'k⟩, rfl⟩
    apply mem_of_commute_cartanSubalgebra R h𝔥.1.1
    intro Y hY
    have hθ := lieCartan_mem_of_isThetaStableCartan h𝔥.1 hY
    set Yk : R.lieAlgebra := (2⁻¹ : ℝ) • (Y + R.lieCartan Y) with hYk_def
    set Yp : R.lieAlgebra := (2⁻¹ : ℝ) • (Y - R.lieCartan Y) with hYp_def
    have hYk : Yk ∈ R.realKAlgebra := by
      rw [mem_realKAlgebra, hYk_def, SetLike.val_smul, AddMemClass.coe_add, coe_lieCartan,
        R.dagger.apply_smul, R.dagger.apply_add, map_neg, R.dagger.apply_apply]
      module
    have hYp_p : Yp ∈ R.pSpace := by
      rw [mem_pSpace, hYp_def, SetLike.val_smul, AddSubgroupClass.coe_sub, coe_lieCartan,
        R.dagger.apply_smul, map_sub, map_neg, R.dagger.apply_apply]
      module
    have hYk_h : Yk ∈ 𝔥 := 𝔥.smul_mem _ (𝔥.add_mem hY hθ)
    have hYp_h : Yp ∈ 𝔥 := 𝔥.smul_mem _ (𝔥.sub_mem hY hθ)
    have hYp_a : Yp ∈ R.lieSplitComponent := by
      rw [← inf_pSpace_eq_lieSplitComponent h𝔥]
      exact ⟨hYp_h, hYp_p⟩
    have hsum : Y = Yk + Yp := by
      rw [hYk_def, hYp_def, ← smul_add]
      module
    rw [hsum, AddMemClass.coe_add]
    exact (hc _ ⟨Yk, ⟨hYk_h, hYk⟩, rfl⟩).add_right
      (R.commute_of_mem_lieSplitComponent hYp_a X').symm

variable (R)

/-- The value in `𝔸ˣ` of the exponential of `⁰G` on `𝔥 ∩ ⁰𝔤`. -/
theorem zeroGroupUnitsEquiv_cartanZeroExp {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
    (Y : R.cartanZeroLieAlgebra 𝔥) :
    ((R.zeroGroupUnitsEquiv (R.cartanZeroExp 𝔥 Y) : R.zeroGroupToUnits.range) : 𝔸ˣ) =
      expUnit 𝔸 (Y : 𝔸) := by
  have h : R.zeroGroupUnitsEquiv (R.cartanZeroExp 𝔥 Y) =
      R.isExpLieAlgebra_zeroGroupUnits.expG ⟨(Y : 𝔸), (Submodule.mem_inf.1 Y.2).2⟩ :=
    (zeroRangeEquiv R).apply_symm_apply _
  rw [h]
  rfl

end RealReductiveGroup

open RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **An elliptic Cartan subgroup of a connected `⁰G` is the image of the exponential map.**
Write `b = t exp X` with `t ∈ B ∩ K` and `X ∈ 𝔥 ∩ 𝔭 ∩ ⁰𝔤` (`exists_cartanSubgroupPolar`). The
group `K` is compact and connected, `𝔱 = 𝔥 ∩ 𝔨` is maximal commutative in its Lie algebra, and `t`
commutes with `𝔱`, so `t = exp Y` with `Y ∈ 𝔱`. Then `b = exp (Y + X)` with
`Y + X ∈ 𝔥 ∩ ⁰𝔤`. -/
theorem ellipticCartanSubgroupExp (R : RealReductiveGroup 𝔸 G) :
    EllipticCartanSubgroupExpStatement.{u, v} R := by
  intro hconn 𝔥 h𝔥 b hb
  have hK'c := R.isCompact_compactToUnits_range
  have h𝔱 := isMaximalCommutative_inf_realKAlgebra h𝔥
  obtain ⟨e, he⟩ := R.exists_cartanSubgroupPolar h𝔥.1
  obtain ⟨⟨t, X⟩, hb'⟩ := e.surjective ⟨b, hb⟩
  have hbe := he t X
  rw [hb'] at hbe
  let tk : R.maximalCompact := ⟨((t : R.zeroGroup) : G), t.2.2⟩
  have htc : ∀ Y ∈ (𝔥.toSubmodule ⊓ R.realKAlgebra.toSubmodule).map
      R.lieAlgebra.toSubmodule.subtype, Commute (R.compactToUnits tk : 𝔸) Y := by
    rintro _ ⟨Y, hY, rfl⟩
    exact (R.adjoint_eq_self_iff_commute _ Y).mp (t.2.1 Y hY.1)
  obtain ⟨Y, ⟨Y', ⟨hY'h, hY'k⟩, rfl⟩, hYt⟩ := exists_mem_expUnit_eq_of_commute
    R.isInvariantPositiveForm_compactToUnits_range le_rfl hK'c
    R.isConnected_compactToUnits_range h𝔱 ⟨tk, rfl⟩ htc
  have hsum_h : Y' + (X : R.lieAlgebra) ∈ 𝔥 := 𝔥.add_mem hY'h X.2.1
  have hsum_0 : Y' + (X : R.lieAlgebra) ∈ R.lieZeroGroup :=
    R.lieZeroGroup.add_mem (R.realKAlgebra_le_lieZeroGroup hY'k) X.2.2.2
  have hW0 : ((Y' + (X : R.lieAlgebra) : R.lieAlgebra) : 𝔸) ∈ R.zeroGroupLieAlgebra := by
    rw [← R.range_zeroLieAlgebraInclusion] at hsum_0
    obtain ⟨Z, hZ⟩ := hsum_0
    rw [← hZ]
    exact Z.2
  refine ⟨⟨((Y' + (X : R.lieAlgebra) : R.lieAlgebra) : 𝔸), ⟨⟨_, hsum_h⟩, rfl⟩, hW0⟩, ?_⟩
  apply R.zeroGroupUnitsEquiv.injective
  apply Subtype.ext
  rw [R.zeroGroupUnitsEquiv_cartanZeroExp]
  change expUnit 𝔸 _ = R.toUnits ((b : R.zeroGroup) : G)
  rw [hbe, map_mul, AddMemClass.coe_add,
    expUnit_add_of_commute (R.commute_of_mem_thetaStableCartan h𝔥.1 hY'h X.2.1), R.toUnits_exp]
  congr 1

end Langlands.RealReductive
