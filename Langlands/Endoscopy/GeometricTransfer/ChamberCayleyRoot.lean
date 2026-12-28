import Langlands.Endoscopy.GeometricTransfer.ChamberCayleyRay
import Langlands.Representation.RealReductive.CayleyTransformCartan
import Langlands.Representation.RealReductive.CartanPositiveSystemExists
import Langlands.Representation.RealReductive.RhoCoverCharacterDescent
import Langlands.Representation.RealReductive.InvariantIntegralWallExtension

/-! # Constructing a Cayley wall along a simple root hyperplane -/

noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.Cayley
open Langlands.RealReductive Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe p q
variable {𝔸 : Type p} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type q} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {H : LieSubalgebra ℝ R.lieAlgebra} {P : Finset (H →ₗ[ℝ] ℂ)}

/-- A ray tangent to just one pair of opposite root hyperplanes at the base point.
The base point can lie on additional root hyperplanes. -/
structure RootRay (R : RealReductiveGroup 𝔸 G) (H : LieSubalgebra ℝ R.lieAlgebra)
    (P : Finset (H →ₗ[ℝ] ℂ)) where
  connected : R.IsConnectedRealPoints
  cartan : R.IsThetaStableCartan H
  pos : R.IsCartanPositiveSystem H P
  α : H →ₗ[ℝ] ℂ
  imaginary : R.IsNoncompactImaginaryCartanRoot H α
  x : R.rhoCover H P
  X : R.cartanZeroLieAlgebra H
  base : (R.cartanRootCharacter H α x.val.1 : ℂ) = 1
  tangent : α (R.cartanZeroToCartan H X) = 0
  transverse : ∀ β ∈ P, β ≠ α → β ≠ -α → (R.cartanRootCharacter H β x.val.1 : ℂ) = 1 →
    β (R.cartanZeroToCartan H X) ≠ 0

namespace RootRay
variable (S : RootRay R H P)

def path (t : ℝ) : R.rhoCover H P :=
  S.x * R.rhoCoverExp S.connected S.cartan S.pos (t • S.X)

theorem root (t : ℝ) : (R.cartanRootCharacter H S.α (S.path t).val.1 : ℂ) = 1 := by
  rw [path, cartanRootCharacter_mul_rhoCoverExp S.connected S.cartan S.pos S.imaginary.1.1,
    map_smul, map_smul, S.tangent, smul_zero, Complex.exp_zero, S.base, one_mul]

theorem simple : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ β ∈ P, β ≠ S.α → β ≠ -S.α →
    (R.cartanRootCharacter H β (S.path t).val.1 : ℂ) ≠ 1 := by
  obtain ⟨ρ, hp, hρ⟩ := exists_ball_chartRoot S.x
  have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hv : Tendsto (fun t : ℝ => t • S.X) (𝓝[>] 0) (𝓝 0) := by
    simpa using h.smul (tendsto_const_nhds (x := S.X))
  filter_upwards [hv.eventually (Metric.ball_mem_nhds _ hp), self_mem_nhdsWithin]
    with t ht ht0 β hβ hn hm he
  rw [path, cartanRootCharacter_mul_rhoCoverExp_eq_chartRoot S.connected S.cartan S.pos _ hβ,
    chartRoot_eq_one_iff hρ ht hβ, chartRoot_zero, map_smul, map_smul] at he
  exact S.transverse β hβ hn hm he.1 ((smul_eq_zero.mp he.2).resolve_left (ne_of_gt ht0))

/-- Lifting the projected ray to the new cover preserves its projection to the group. -/
theorem projection {H' : LieSubalgebra ℝ R.lieAlgebra} (hH' : R.IsThetaStableCartan H')
    {P' : Finset (H' →ₗ[ℝ] ℂ)} (hP' : R.IsCartanPositiveSystem H' P')
    {y : R.rhoCover H' P'} (hy : y.val.1.val = S.x.val.1.val)
    {Y : R.cartanZeroLieAlgebra H'} (hY : (Y : 𝔸) = (S.X : 𝔸)) (t : ℝ) :
    (y * R.rhoCoverExp S.connected hH' hP' (t • Y)).val.1.val = (S.path t).val.1.val := by
  change y.val.1.val * R.cartanZeroExp H' (t • Y) = S.x.val.1.val * R.cartanZeroExp H (t • S.X)
  rw [hy]
  congr 1
  apply congrArg R.zeroGroupExp
  exact Subtype.ext (congrArg (fun z : 𝔸 => t • z) hY)

set_option maxHeartbeats 2200000

/-- A simple ray produces a wall with the prescribed source measures and
with one higher split rank. Its transformed lift is an exponential ray with
the projected tangent vector. -/
theorem exists_wall (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (h : Measure (R.cartanSubgroup H)) [h.IsHaarMeasure] [IsMulRightInvariant h]
    (ν : Measure (LeftQuotient (R.cartanSubgroup H))) (hc : IsCompatible (R.cartanSubgroup H) μ h ν) :
    ∃ (H' : LieSubalgebra ℝ R.lieAlgebra) (P' : Finset (H' →ₗ[ℝ] ℂ)) (L : Wall R H H' P P')
      (y : R.rhoCover H' P'), R.splitRank H' = R.splitRank H + 1 ∧
      L.d = d ∧ L.μ = μ ∧ L.h = h ∧ L.ν = ν ∧ L.α = S.α ∧ L.s = S.path ∧
      y.val.1.val = S.x.val.1.val ∧ (L.project S.X : 𝔸) = (S.X : 𝔸) ∧
      L.z = L.ray y (L.project S.X) ∧ L.OnRay y (L.project S.X) := by
  obtain ⟨T, U, V, ht, hu, hbr⟩ :=
    exists_normalizedNoncompactCartanRootPlane_of_isThetaStableCartan S.cartan S.imaginary
  let H' := cayleyCartan S.cartan.1 hu
  have hH' : R.IsThetaStableCartan H' :=
    isThetaStableCartan_cayleyCartan S.cartan S.imaginary.1 hu
  let split : R.cartanZeroLieAlgebra H' :=
    ⟨(V : 𝔸), right_mem_cartanZeroLieAlgebra_cayleyCartan S.cartan.1 S.imaginary.1 hu⟩
  let κ := cayleyProjection S.cartan.1 S.imaginary.1 hu ht
  have hκ : (κ S.X : 𝔸) = (S.X : 𝔸) := by
    simp only [κ, coe_cayleyProjection, S.tangent, Complex.zero_im, zero_smul, sub_zero]
  obtain ⟨P', hP'⟩ := exists_isCartanPositiveSystem hH'
  have hx : S.x.val.1.val ∈ R.cartanSubgroup H' :=
    mem_cartanSubgroup_cayleyCartan S.cartan S.imaginary.1 hu _ S.base
  obtain ⟨y, hy⟩ := R.rhoCoverProjection_surjective H' P' ⟨_, hx⟩
  have hy' : y.val.1.val = S.x.val.1.val := congrArg Subtype.val hy
  let z := fun t : ℝ => y * R.rhoCoverExp S.connected hH' hP' (t • κ S.X)
  have hz : ∀ t, (z t).val.1.val = (S.path t).val.1.val := S.projection hH' hP' hy' hκ
  obtain ⟨h', hh', hr', ν', hc'⟩ := exists_isCompatible_cartanSubgroup S.connected hH' μ
  let L : Wall R H H' P P' := {
    connected := S.connected
    cartan := S.cartan
    cartan' := hH'
    pos := S.pos
    pos' := hP'
    α := S.α
    imaginary := S.imaginary
    T := T
    Y := U
    V := V
    normal := ht
    plane := hu
    bracket := hbr
    split := split
    project := κ
    kernel := fun _ => mem_cayleyCartan S.cartan.1 hu
    vector := rfl
    formula := coe_cayleyProjection S.cartan.1 S.imaginary.1 hu ht
    s := S.path
    z := z
    simple := by
      filter_upwards [S.simple] with t ht'
      exact ⟨S.root t, ht', hz t, fun _ _ hβ => cartanRootCharacter_cayleyCartan_ne_one
        S.cartan S.imaginary.1 hu S.pos _ ht' _ (hz t) hβ⟩
    d := d
    μ := μ
    h := h
    h' := h'
    haarH' := hh'
    right' := hr'
    ν := ν
    ν' := ν'
    compatible := hc
    compatible' := hc' }
  exact ⟨H', P', L, y, splitRank_cayleyCartan S.cartan S.imaginary.1 hu, rfl, rfl, rfl, rfl,
    rfl, rfl, hy', hκ, rfl, Eventually.of_forall fun _ => rfl⟩

end RootRay
end Langlands.Endoscopy.GeometricTransfer.Cayley
