import Langlands.BaseChange.Unitary.SimpleRootBallShells
import Langlands.GroupScheme.Dynamic.CommonTorusIntersectionDeterminants
import Langlands.Geometry.Building.CocharacterUniformizerEvaluation

/-! # The common positive weight sum in a simple reflection -/
noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary.PrincipalSeries.SimpleRootBall

universe u

variable {k G : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
  {M : RationalBorelModel k B} (D : RationalRootModel M R)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000

private local instance : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
private local instance : Smooth M.group.X.hom := M.reductive.smooth
private local instance : Mono D.splitInclusion.hom.hom.left :=
  D.isMaximalSplitTorus_splitInclusion.1.mono

variable {i : Fin R.count} {b : characterLattice D.split} (hb : IsBase D i b)
    (ν : cocharacterLattice D.split) (hν : IsGenericCocharacter D.splitInclusion ν)
    (hP : (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ D.splitInclusion)).IsRepresentedBy
      M.borelMap)
    (w : relativeWeylGroup D.splitInclusion) (hw : D.relativeWeylEquiv w = R.reflection i)

local notation "ξ" => relativeWeylCocharacterAction D.splitInclusion w (-ν)
local notation "P" => fun α => 0 < latticePairing D.split α ν ∧ 0 < latticePairing D.split α ξ

include hw hν hP hb in
/-- Only the long root and its possible half contribute to the common positive sum. -/
theorem common_weight_sum (hi : i ∈ R.simple) :
    regionWeightCharacter D.splitInclusion P =
      (rationalCharacters.equivCharacterLattice D.split).symm
        ((R.kind i).weightedMultiplicity • D.positiveRoots i) := by
  classical
  let a := D.positiveRoots i
  have hr := reflected_positive D ν hν hP w hw hi
  have ha := ((D.mem_borelSplitRoots_iff ν hν hP _).mp (long_positive D i)).2
  have hpa : (P) a := ⟨ha, (hr i).mpr rfl⟩
  have hfa : Module.finrank k (weightSpace D.splitInclusion a) = (R.kind i).residueDegree :=
    (D.finrank_weightSpace_borel ν hP a ha.le).symm.trans (D.rootMultiplicity i)
  unfold regionWeightCharacter
  rw [finsum_eq_sum_of_support_subset _ (s := ({a, b} : Finset _))]
  · rcases hb with ⟨f, hf, he⟩ | ⟨f, hf, he⟩
    · change b = a at he
      subst b
      rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.sum_singleton,
        ite_eq_left hpa, hfa, hf, map_nsmul]
      rfl
    · have hpb : (P) b := by
        change 2 • b = a at he
        obtain ⟨h, h'⟩ := hpa
        rw [← he, two_nsmul, map_add, LinearMap.add_apply] at h h'
        exact ⟨by omega, by omega⟩
      have hfb := (D.finrank_weightSpace_borel ν hP b hpb.1.le).symm.trans
        (D.halfRootMultiplicity i f b hf he)
      have hab : a ∉ ({b} : Finset _) := by
        rw [Finset.mem_singleton]
        intro hab
        have e : 2 • b = b := he.trans hab
        have := congrArg (fun x => latticePairing D.split x ν) e
        simp only [two_nsmul, map_add, LinearMap.add_apply] at this
        have := hpb.1
        omega
      rw [Finset.sum_insert hab, Finset.sum_singleton, ite_eq_left hpa, ite_eq_left hpb, hfa, hfb, hf,
        RankOneKind.residueDegree, RankOneKind.weightedMultiplicity, ← map_nsmul, ← map_nsmul,
        mul_comm 2 f, mul_smul, he, ← map_add, ← add_smul, ← two_mul, mul_comm 2 f]
  · intro α hα
    simp only [Function.mem_support] at hα
    have hp : (P) α := by
      by_contra h
      exact hα (by rw [ite_eq_right h, zero_smul])
    have hrt : α ∈ relativeRoots D.splitInclusion := by
      refine ⟨?_, fun h => hα ?_⟩
      · intro h
        have := hp.1
        simp [h] at this
      · rw [ite_eq_left hp, h, finrank_bot, zero_smul]
    have h := (D.mem_borelSplitRoots_iff ν hν hP _).mpr ⟨hrt, hp.1⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    rcases (D.positiveRoots_complete _).mp h with ⟨j, rfl⟩ | ⟨j, f, hf, he⟩
    · exact .inl (congrArg D.positiveRoots ((hr j).mp hp.2))
    · have hj : j = i := (hr j).mp (by
        have := hp.2
        rw [← he, two_nsmul, map_add, LinearMap.add_apply]; omega)
      subst j
      rcases hb with ⟨g, hg, _⟩ | ⟨g, _, hg⟩
      · rw [hg] at hf; contradiction
      right
      apply D.characterCoordinates.injective
      apply AddMonoidHom.ext
      intro x
      have hh := DFunLike.congr_fun (congrArg D.characterCoordinates (he.trans hg.symm)) x
      simp only [two_nsmul, map_add, AddMonoidHom.add_apply] at hh
      omega

include hw hν hP hb in
/-- The determinant character on the uniformizer point. -/
theorem common_weight_eval (hi : i ∈ R.simple) (h2 : R.root i (D.lattice ν) = 2) :
    rationalCharacterEval (regionWeightCharacter D.splitInclusion P)
      (CocharacterUniformizer.cocharacterPoints k D.split ν D.uniformizer) =
        D.uniformizer ^ ((R.kind i).weightedMultiplicity * 2) := by
  rw [common_weight_sum D hb ν hν hP w hw hi,
    CocharacterUniformizer.rationalCharacterEval_cocharacterPoints, map_nsmul,
    LinearMap.smul_apply, nsmul_eq_mul, ← D.pairing, h2, ← zpow_natCast]
  simp

end Langlands.BaseChange.Unitary.PrincipalSeries.SimpleRootBall
