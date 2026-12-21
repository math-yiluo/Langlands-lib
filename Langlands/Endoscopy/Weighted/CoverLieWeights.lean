import Langlands.Endoscopy.Weighted.CentralProjection.IsogenyDenominatorProof
import Langlands.Endoscopy.Weighted.DiagramCentersProof
import Langlands.Endoscopy.Weighted.LocalExponential.Residue
import Langlands.GroupScheme.SimplyConnected.SplitNecessity
import Langlands.GroupScheme.Reductive.RootDatumExistence
import Langlands.GroupScheme.Lie.DynamicPointCount
import Langlands.GroupScheme.ClosedSubgroupMonomorphism

/-! # From bounds on root values to bounds on all character values -/

noncomputable section
open CategoryTheory AlgebraicGeometry

namespace Langlands.Endoscopy.Weighted.RationalLie.CoverDifferential

open GroupScheme

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Weyl

variable {I X Y : Type*} [Finite I] [AddCommGroup X] [AddCommGroup Y]
  [Module.Free ℤ X] [Module.Finite ℤ X] (P : RootDatum I X Y)

omit [Module.Finite ℤ X] in
/-- The Weyl norm vanishes when the coroots span, and each term is congruent
modulo the root lattice to the original weight. -/
private theorem card_smul_mem (hc : P.corootSpan ℤ = ⊤) (x : X) :
    Nat.card P.weylGroup • x ∈ P.rootSpan ℤ := by
  classical
  let := Ngo.finite_weylGroup P
  let := Fintype.ofFinite P.weylGroup
  have hz : P.weylGroupRootRep.norm x = 0 := by
    have hi : P.weylGroupRootRep.norm x ∈ P.weylGroupRootRep.invariants :=
      fun g => P.weylGroupRootRep.self_norm_apply g x
    apply (LinearMap.IsPerfPair.bijective_left P.toLinearMap).injective
    rw [map_zero, ← LinearMap.ker_eq_top]
    apply top_unique
    rw [← hc]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (DiagramCentersProof.weyl_fixed_iff P _).mp hi i
  have he : (∑ w : P.weylGroup, (x - P.weylGroupRootRep w x)) ∈ P.rootSpan ℤ := by
    apply Submodule.sum_mem
    intro w _
    rw [← neg_sub]
    exact (P.rootSpan ℤ).neg_mem (DiagramCentersProof.weyl_sub_mem P w x)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card] at he
  simp only [Representation.norm, LinearMap.sum_apply] at hz
  rwa [hz, sub_zero] at he

/-- All characters satisfy the same strict bound on their additive values as
the roots when the order of the Weyl group is a unit. -/
theorem character_bound (hc : P.corootSpan ℤ = ⊤) {E : Type*} [NormedField E]
    [IsUltrametricDist E] {p : ℕ} [Fact p.Prime] (hp : ‖(p : E)‖ < 1)
    (hd : Module.finrank ℤ X + 1 < p) (v : X →+ E) {R : ℝ} (hR : 0 < R)
    (hv : ∀ i, ‖v (P.root i)‖ < R) (x : X) : ‖v x‖ < R := by
  let := Ngo.finite_weylGroup P
  have hinj : Function.Injective P.weylGroupRootRep := by
    intro g h he
    apply Subtype.ext
    apply RootPairing.Equiv.weightHom_injective P
    ext t
    exact DFunLike.congr_fun he t
  have hnd : ¬ p ∣ Nat.card P.weylGroup :=
    ((CentralProjection.isogenyDenominator.{0,0,0,_,_} p Fact.out).1 P.weylGroupRootRep hinj hd).1
  have hunit := le_of_not_gt (mt (LocalExp.norm_nat_lt_one hp _).mpr hnd)
  let S : AddSubgroup X := AddSubgroup.ofSub {t | ‖v t‖ < R}
    ⟨0, by simp [hR]⟩ (fun a ha b hb => by
      change ‖v (a + -b)‖ < R
      rw [map_add, map_neg]
      apply (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      rw [norm_neg]
      exact max_lt ha hb)
  have hs : P.rootSpan ℤ ≤ S.toIntSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hv i
  have h : ‖v (Nat.card P.weylGroup • x)‖ < R := hs (card_smul_mem P hc x)
  rw [map_nsmul, nsmul_eq_mul, norm_mul] at h
  exact lt_of_le_of_lt (le_mul_of_one_le_left (norm_nonneg _) hunit) h

end Weyl

/-- Apply the Weyl norm on an actual split maximal torus of a simply connected group. -/
theorem torus_bound {E : Type u} [NormedField E] [IsUltrametricDist E]
    {H : GroupScheme (Spec (CommRingCat.of E))} [IsAffineHom H.X.hom]
    (hH : IsSimplyConnected H) {T : CommGroupScheme (Spec (CommRingCat.of E))}
    [IsAffineHom T.toGrp.X.hom] (hT : IsSplitTorus T.toGrp) {j : T.toGrp ⟶ H}
    (hj : IsMaximalTorus j) {p : ℕ} [Fact p.Prime] (hp : ‖(p : E)‖ < 1)
    (hd : Module.finrank E (Additive (lieKernel H E)) + 1 < p)
    (v : characterLattice T →+ E) {R : ℝ} (hR : 0 < R)
    (hv : ∀ α ∈ roots j, ‖v α‖ < R) (χ : characterLattice T) : ‖v χ‖ < R := by
  have hG := hH.isSemisimple.isConnectedReductive
  have := hG.smooth
  obtain ⟨J, hJ, P, hP, hred⟩ := rootDatumExistence E H hG T hT j hj
  have hc := splitSimplyConnectedCorootSpan E H hH T hT j hj J P hP hred
  have hr : Module.finrank ℤ (characterLattice T) + 1 < p := by
    rw [hT.finrank_characterLattice_eq_lieDimension]
    have : Mono j.hom.hom := IsClosedSubgroup.mono_overHom hj.2.1
    exact lt_of_le_of_lt (Nat.add_le_add_right
      (LinearMap.finrank_le_finrank_of_injective (Lie.targetMapLinear_injective j E)) 1) hd
  obtain ⟨I, _, ⟨e⟩⟩ := hT
  let eX : characterLattice T ≃ₗ[ℤ] (I → ℤ) :=
    ((characterLattice.congr (CommGroupScheme.isoOfGroupIso e)).trans
      (splitTorus.characterLatticeEquiv E I)).toIntLinearEquiv
  let : Module.Free ℤ (characterLattice T) := Module.Free.of_equiv eX.symm
  let : Module.Finite ℤ (characterLattice T) := Module.Finite.equiv eX.symm
  exact character_bound P hc hp hr v hR (fun i => hv _ (hP.2.1 ▸ Set.mem_range_self i)) χ

end Langlands.Endoscopy.Weighted.RationalLie.CoverDifferential
