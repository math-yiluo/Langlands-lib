import Langlands.Geometry.Building.TorusFiltration.ConnectedModelProof
import Langlands.Geometry.Building.TorusFiltration.FunctorialityProof
import Langlands.Geometry.Building.TorusFiltration.PositivePowerSaturation
import Langlands.GroupScheme.IntegralModel.AdicCongruenceTopology
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup

/-! # Positive minimal congruent terms under a closed map with a norm -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Topology
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj NNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

namespace Langlands.Geometry.Building

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => inertiaFixedField F
local notation "p" => ringChar (IsLocalRing.ResidueField (fixedFieldIntegers F))

variable (T U : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
  [IsAffine T.X.left] [IsAffine U.X.left] (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp)

omit [IsAffine T.X.left] in
/-- A positive-depth point has a power by a power of the residue characteristic in
each identity neighborhood of the rational-point topology. -/
theorem exists_pPower_mem_nhds_one_of_mem_minimalCongruentPlus
    {x : rationalPoints U.toGrp} (hx : x ∈ minimalCongruentPlus F U hU 0)
    {V : Set (rationalPoints U.toGrp)} :
    letI : TopologicalSpace K := fixedFieldTopology F
    letI : TopologicalSpace (rationalPoints U.toGrp) := rationalPointTopology K U.X
    V ∈ 𝓝 (1 : rationalPoints U.toGrp) → ∃ d : ℕ, x ^ (p ^ d) ∈ V := by
  let : TopologicalSpace K := fixedFieldTopology F
  let : TopologicalSpace (rationalPoints U.toGrp) := rationalPointTopology K U.X
  intro hV
  obtain ⟨n, hn⟩ := (connectedNeronModel F U hU).congruenceSubgroupAt_cofinal_unramified F V hV
  obtain ⟨d, hd⟩ := exists_pPower_mem_minimalCongruentPoints_of_mem_plus F U hU hx (n : ℕ)
  rw [minimalCongruentPoints_pnat] at hd
  exact ⟨d, hn hd⟩

/-- A closed map of tori whose composite with a norm is a power prime to
the residue characteristic pulls back every ordinary positive depth exactly. -/
theorem minimalCongruentPoints_comap_eq_of_norm (v : T ⟶ U) (n : U ⟶ T)
    (hv : IsClosedSubgroup (CommGroupScheme.groupHom v))
    {m : ℕ} (hm : m.Coprime p)
    (hn : ∀ x : rationalPoints T.toGrp,
      rationalPoints.map (CommGroupScheme.groupHom (v ≫ n)) x = x ^ m)
    {r : ℝ≥0} (hr : 0 < r) :
    (minimalCongruentPoints F U hU r).comap (rationalPoints.map (CommGroupScheme.groupHom v)) =
      minimalCongruentPoints F T hT r := by
  let vK := rationalPoints.map (CommGroupScheme.groupHom v)
  let nK := rationalPoints.map (CommGroupScheme.groupHom n)
  let P := minimalCongruentPoints F T hT r
  let Q := minimalCongruentPoints F U hU r
  refine le_antisymm ?_ fun x hx => minimalCongruentFunctoriality F T U hT hU v r
    (Subgroup.mem_map_of_mem vK hx)
  intro x hx
  change vK x ∈ Q at hx
  have hxm : x ^ m ∈ P := by
    rw [← hn]
    change nK (vK x) ∈ P
    exact minimalCongruentFunctoriality F U T hU hT n r (Subgroup.mem_map_of_mem nK hx)
  let : TopologicalSpace K := fixedFieldTopology F
  let : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology K T.X
  let : TopologicalSpace (rationalPoints U.toGrp) := rationalPointTopology K U.X
  obtain ⟨M, _, _, hM⟩ := minimalCongruentConnectedModel F T hT r
  have hP : (P : Set (rationalPoints T.toGrp)) ∈ 𝓝 (1 : rationalPoints T.toGrp) := by
    change (↑(minimalCongruentPoints F T hT r) : Set (rationalPoints T.toGrp)) ∈ 𝓝 _
    rw [← hM]
    exact (M.isOpen_integralPoints_unramified F).mem_nhds M.integralPoints.one_mem
  let : IsClosedImmersion (CommGroupScheme.groupHom v).hom.hom.left := hv
  have hEmb : IsEmbedding vK := isEmbedding_rationalPointMap K (CommGroupScheme.groupHom v).hom.hom
  rw [hEmb.isInducing.nhds_eq_comap, map_one vK, Filter.mem_comap] at hP
  obtain ⟨V, hV, hVP⟩ := hP
  have hxplus : vK x ∈ minimalCongruentPlus F U hU 0 :=
    Set.mem_iUnion.mpr ⟨⟨r, hr⟩, hx⟩
  obtain ⟨d, hd⟩ := exists_pPower_mem_nhds_one_of_mem_minimalCongruentPlus F U hU hxplus hV
  have hxd : x ^ (p ^ d) ∈ P := hVP (by rwa [Set.mem_preimage, map_pow])
  have hc : IsCoprime (m : ℤ) ((p ^ d : ℕ) : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using hm.pow_right d)
  obtain ⟨a, b, hab⟩ := hc
  have h : x ^ (a * (m : ℤ) + b * ((p ^ d : ℕ) : ℤ)) ∈ P := by
    rw [zpow_add, mul_comm a, mul_comm b, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    exact P.mul_mem (P.zpow_mem hxm a) (P.zpow_mem hxd b)
  rwa [hab, zpow_one] at h

end Langlands.Geometry.Building
