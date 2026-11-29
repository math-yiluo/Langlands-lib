import Langlands.GroupScheme.Rational.EndpointReductions
import Langlands.GroupScheme.Rational.ParabolicIntersectionCentralizerProof
import Langlands.GroupScheme.Rational.SubgroupRelativeRootComparison
import Langlands.GroupScheme.Rational.TypeD5ClosedSubgroupRank

/-! # The simple-rank bound for a reductive subgroup of a proper parabolic -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

private theorem characterFinrank_eq_torusDimension {k : Type u} [Field k]
    {T : CommGroupScheme (Spec (CommRingCat.of k))} [IsAffineHom T.toGrp.X.hom]
    (hT : IsSplitTorus T.toGrp) :
    Module.finrank ℤ (characterLattice T) = Lie.dimension T.toGrp := by
  change Module.finrank ℤ (characterLattice T) = Module.finrank k (Additive (lieKernel T.toGrp k))
  rw [hT.finrank_lieKernel_eq_cocharacter]
  obtain ⟨I, _, ⟨e⟩⟩ := hT
  let eT : T ≅ splitTorus.commGroupScheme (Spec (CommRingCat.of k)) I :=
    CommGroupScheme.isoOfGroupIso e
  let eχ : characterLattice T ≃ₗ[ℤ] (I → ℤ) :=
    ((characterLattice.congr eT).trans (splitTorus.characterLatticeEquiv k I)).toIntLinearEquiv
  let eν : cocharacterLattice T ≃ₗ[ℤ] (I → ℤ) :=
    ((cocharacterLattice.congr eT).trans (splitTorus.cocharacterLatticeEquiv k I)).toIntLinearEquiv
  exact eχ.finrank_eq.trans eν.finrank_eq.symm

/-- Over an algebraically closed field, the number of simple roots of a
connected reductive subgroup inside a proper parabolic is strictly less than the
dimension of an ambient maximal torus. Both groups have supplied split pinnings. -/
def ProperParabolicSimpleRankStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k]
    (G H P : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffineHom H.X.hom]
    (q : SplitPinning G) (p : SplitPinning H) (i : H ⟶ G) (j : P ⟶ G),
    IsClosedSubgroup i → IsParabolicSubgroup j → SubgroupFunctor.range j ≠ ⊤ →
    SubgroupFunctor.range i ≤ SubgroupFunctor.range j →
      haveI := q.isSplitTorus.isAffineHom
      Nat.card p.base.support < Lie.dimension q.torus.toGrp

theorem properParabolicSimpleRank : ProperParabolicSimpleRankStatement.{u} := by
  classical
  intro k _ _ G H P _ _ _ q p i j hi hj hproper hle
  let : IsAffineHom p.torus.toGrp.X.hom := p.isSplitTorus.isAffineHom
  let : IsAffineHom q.torus.toGrp.X.hom := q.isSplitTorus.isAffineHom
  let : IsClosedImmersion i.hom.hom.left := hi
  let : Mono i.hom.hom := Over.mono_of_mono_left _
  let : IsClosedImmersion j.hom.hom.left := hj.isClosedSubgroup
  let : Mono j.hom.hom := Over.mono_of_mono_left _
  let B := p.rootDatum
  let t := p.inclusion ≫ i
  have hdim := p.torusDimension_le_of_closedSubgroup q i hi
  by_contra hlt
  have hq : Lie.dimension q.torus.toGrp ≤ Nat.card p.base.support := by omega
  have ht : IsMaximalTorus t := hdim.2 (hq.trans p.card_base_le_torusDimension)
  let : IsClosedImmersion t.hom.hom.left := ht.2.1
  let : Mono t.hom.hom := Over.mono_of_mono_left _
  obtain ⟨f, hf⟩ := SubgroupFunctor.exists_factor_of_range_le
    ((SubgroupFunctor.range_comp_le p.inclusion i).trans hle)
  obtain ⟨ν, hν⟩ := exists_fixedTorusCocharacter_range_eq_parabolic
    q.isConnectedReductive ht hj f hf
  have hν0 : ν ≠ 0 := by
    intro hz
    rw [hz, groupHom_zero_comp_eq_trivialCocharacter, Dynamic.parabolic_trivialCocharacter] at hν
    exact hproper hν
  -- Every root of H and its negative occur among the nonnegative weights of P.
  have hnonnegative (α : characterLattice p.torus) (hα : α ∈ roots p.inclusion) :
      0 ≤ latticePairing p.torus α ν := by
    have hα' : α ∈ RelativeRoot.subgroupRelativeRoots t (SubgroupFunctor.range i) := by
      rw [← RelativeRoot.relativeRoots_eq_subgroupRelativeRoots_range p.inclusion i]
      exact hα
    have hα'' := RelativeRoot.subgroupRelativeRoots_mono t hle hα'
    rw [hν, RelativeRoot.subgroupRelativeRoots_dynamicParabolic p.isSplitTorus t ν] at hα''
    exact hα''.2
  have hroot (a : p.rootIndex) : B.root a ∈ roots p.inclusion :=
    p.isRootDatum.2.1 ▸ Set.mem_range_self a
  have hzero (a : p.rootIndex) : B.toLinearMap (B.root a) ν = 0 := by
    have hp := hnonnegative _ (hroot a)
    have hn := hnonnegative _ (hroot (B.reflectionPerm a a))
    rw [B.root_reflectionPerm, B.reflection_apply_self, map_neg, LinearMap.neg_apply] at hn
    rw [p.isRootDatum.1]
    omega
  -- Adjoin a character detected by ν to the independent simple roots of H.
  let ev := B.toLinearMap.flip ν
  obtain ⟨α, hα⟩ : ∃ α, ev α ≠ 0 := by
    by_contra! h
    apply hν0
    apply (LinearMap.IsPerfPair.bijective_right B.toLinearMap).1
    ext α
    simpa [ev] using h α
  let w : Option p.base.support → characterLattice p.torus :=
    fun a => a.elim α (fun b => B.root b.val)
  have hw : LinearIndependent ℤ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fintype.sum_option] at hc
    change c none • α + ∑ a : p.base.support, c (some a) • B.root a.val = 0 at hc
    have hmul : c none * ev α = 0 := by
      have h := congrArg ev hc
      have hz (a : p.base.support) : ev (B.root a.val) = 0 := hzero a.val
      simpa only [map_add, map_sum, map_smul, hz, mul_zero, Finset.sum_const_zero,
        add_zero, map_zero, smul_eq_mul] using h
    have hc₀ := (mul_eq_zero.mp hmul).resolve_right hα
    have hc₁ : ∑ a : p.base.support, c (some a) • B.root a.val = 0 := by
      simpa only [hc₀, zero_smul, zero_add] using hc
    intro a
    cases a with
    | none => exact hc₀
    | some a => exact Fintype.linearIndependent_iff.mp p.base.linearIndepOn_root _ hc₁ a
  let : Module.Finite ℤ (characterLattice p.torus) := p.isSplitTorus.finite_characterLattice
  have hcard := hw.fintype_card_le_finrank
  rw [Fintype.card_option, ← Nat.card_eq_fintype_card,
    characterFinrank_eq_torusDimension p.isSplitTorus] at hcard
  omega

end Langlands.GroupScheme
