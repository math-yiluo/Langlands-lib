import Langlands.BaseChange.Unitary.SimpleRootBallRay
import Langlands.BaseChange.Unitary.SimpleRootBallFactors
import Langlands.BaseChange.Unitary.RationalBorelWeylWeights
import Langlands.GroupScheme.Rational.RootRankOneFactorizationProof
import Langlands.GroupScheme.Rational.RelativeTitsMulCellReduction

/-! # The prescribed representative and the opposite pair -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot
open Langlands.GroupScheme.RelativeRootSystem Langlands.LinearAlgebra.RationalSpan
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary.PrincipalSeries.SimpleRootBall

universe u

variable {k G : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
  {M : RationalBorelModel k B} (D : RationalRootModel M R)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

private local instance : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
private local instance : Mono D.splitInclusion.hom.hom.left :=
  D.isMaximalSplitTorus_splitInclusion.1.mono

variable {i : Fin R.count} (n : B.WeylRepresentative) (hn : n.classOf = R.reflection i)
  {α : characterLattice D.split} (hα : α ∈ relativeRoots D.splitInclusion)
  (ha : α = D.positiveRoots i ∨ 2 • α = D.positiveRoots i)

include hn in
theorem lift_character_formula (χ : characterLattice D.split) :
    relativeWeylCharacterAction D.splitInclusion (QuotientGroup.mk (lift D n))⁻¹ χ =
      χ - latticePairing D.split χ (D.lattice.symm (R.coroot i)) • D.positiveRoots i := by
  apply D.characterCoordinates.injective
  apply AddMonoidHom.ext
  intro τ
  rw [D.characterCoordinates_weyl_apply, class_lift D n hn, R.reflection_action]
  let cc := D.characterCoordinates.toAddMonoidHom
  let m := latticePairing D.split χ (D.lattice.symm (R.coroot i))
  change cc χ (τ - R.root i τ • R.coroot i) = cc (χ - m • D.positiveRoots i) τ
  rw [map_sub (cc χ), map_zsmul (cc χ), map_sub cc, map_zsmul cc,
    AddMonoidHom.sub_apply, AddMonoidHom.zsmul_apply]
  change cc χ τ - R.root i τ • m = cc χ τ - m • D.characterCoordinates (D.positiveRoots i) τ
  rw [D.characterCoordinates_positiveRoots, zsmul_eq_mul, zsmul_eq_mul]
  exact congrArg (cc χ τ - ·) (mul_comm _ _)

include hn hα ha in
/-- The specified lift realizes the reflection for either root on its ray. -/
theorem lift_reflection :
    IsRelativeReflection D.splitInclusion α (QuotientGroup.mk (lift D n)) := by
  let c := D.lattice.symm (R.coroot i)
  let w : relativeWeylGroup D.splitInclusion := QuotientGroup.mk (lift D n)
  have hc : latticePairing D.split (D.positiveRoots i) c = 2 := by
    rw [← D.pairing, show D.lattice c = R.coroot i from D.lattice.apply_symm_apply _,
      R.coroot_pairing]
  have hex : ∃ ζ : cocharacterLattice D.split, latticePairing D.split α ζ = 2 ∧
      ∀ χ, relativeWeylCharacterAction D.splitInclusion w⁻¹ χ =
        χ - latticePairing D.split χ ζ • α := by
    rcases ha with h | h
    · subst α
      exact ⟨c, hc, lift_character_formula D n hn⟩
    · refine ⟨2 • c, ?_, fun χ => ?_⟩
      · rw [← h, two_nsmul, map_add, LinearMap.add_apply] at hc
        rw [two_nsmul, map_add, hc]
      · dsimp only [w]
        rw [lift_character_formula D n hn, ← h, two_nsmul, two_nsmul, map_add,
          add_zsmul, smul_add]
  obtain ⟨ζ, hζ, hact⟩ := hex
  let f := corootFunctional D.splitInclusion ζ
  have hf : f (rootVector D.splitInclusion ⟨α, hα⟩) = 2 := by
    unfold f
    rw [corootFunctional_rootVector, hζ]
    norm_num
  suffices hh : IsRelativeReflection D.splitInclusion α w⁻¹ by simpa [w] using hh.inv
  refine ⟨hα, f, hf, ?_⟩
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.ext_on_range (span_range_rootVector D.splitInclusion)
  intro β
  let r := (lift D n)⁻¹
  change relativeWeylAction D.splitInclusion (QuotientGroup.mk r)
    (rootVector D.splitInclusion β) = Module.reflection hf (rootVector D.splitInclusion β)
  unfold rootVector
  rw [relativeWeylAction_mk_toRat D.splitInclusion r β.property]
  apply Subtype.ext
  change toRat (relativeWeylCharacterAction D.splitInclusion w⁻¹ β.val) =
    toRat β.val - corootFunctional D.splitInclusion ζ (rootVector D.splitInclusion β) • toRat α
  rw [hact, corootFunctional_rootVector, map_sub, map_zsmul, Int.cast_smul_eq_zsmul]

include hn hα ha in
theorem pair_class {x : rationalPoints M.group} (hx : x ∈ rootPts D α) (hx1 : x ≠ 1)
    {p : rationalPoints M.group × rationalPoints M.group}
    (hp : IsOppositeFactorPair D.splitInclusion α x p) :
    (QuotientGroup.mk (⟨p.1 * x * p.2, hp.2.2⟩ : normalizerPoints D.splitInclusion) :
      relativeWeylGroup D.splitInclusion) = QuotientGroup.mk (lift D n) := by
  have hroot := relativeRootSystem k M.group M.reductive D.split D.splitInclusion
    D.isMaximalSplitTorus_splitInclusion
  have hp' := (rootRankOneFactorization k M.group M.reductive D.split D.splitInclusion
    D.isMaximalSplitTorus_splitInclusion α hα x hx hx1).2 p hp
  exact hroot.eq_of_isRelativeReflection hp'.2.2.1 (lift_reflection D n hn hα ha)

include hn hα ha in
theorem pair_ratio {x : rationalPoints M.group} (hx : x ∈ rootPts D α) (hx1 : x ≠ 1)
    {p : rationalPoints M.group × rationalPoints M.group}
    (hp : IsOppositeFactorPair D.splitInclusion α x p) :
    (n.element : G)⁻¹ * (M.points p.1 * M.points x * M.points p.2) ∈ B.borel.M := by
  have he := pair_class D n hn hα ha hx hx1 hp
  have h : (lift D n).val⁻¹ * (p.1 * x * p.2) ∈ centralizerPoints D.splitInclusion :=
    (QuotientGroup.eq.mp he.symm : (lift D n)⁻¹ *
      (⟨p.1 * x * p.2, hp.2.2⟩ : normalizerPoints D.splitInclusion) ∈
        (centralizerPoints D.splitInclusion).subgroupOf (normalizerPoints D.splitInclusion))
  have hz := centralizerPoints_le_torusCentralizer D.splitInclusion h
  rw [← D.torusCentralizer_splitInclusion.2] at hz
  apply M.torus_eq.le
  exact ⟨_, hz, by simp only [MulEquiv.coe_toMonoidHom, map_mul, map_inv, points_lift]⟩

end Langlands.BaseChange.Unitary.PrincipalSeries.SimpleRootBall
