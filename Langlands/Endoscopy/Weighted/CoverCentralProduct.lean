import Langlands.Endoscopy.Weighted.CoverSpecialIsogeny
import Langlands.GroupScheme.Reductive.DerivedCentralIsogenyProof
import Langlands.GroupScheme.Reductive.ReductiveSimpleFactorDecompositionReduction
import Langlands.GroupScheme.Reductive.RelativeProducts
import Langlands.GroupScheme.IntegralModel.SimplyConnectedCoverModelReduction
import Langlands.GroupScheme.Torus.RelativeReductive
import Langlands.GroupScheme.Torus.MultiplicativeTypeSplitCriterion
import Langlands.GroupScheme.Reductive.MultiplicationBaseChange
import Langlands.GroupScheme.Derived.SemisimplePerfectProof
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.ClosedSubgroupMonomorphism

/-! # Central multiplication on compatible reductive models -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.GroupScheme.IntegralIsogeny

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G D H : GroupScheme (Spec (CommRingCat.of F))}
    {d : D ⟶ G} {π : H ⟶ D}
    {M : LocalFieldIntegralModel F G} {N : LocalFieldIntegralModel F H}
    {Z J : GroupScheme (Spec (CommRingCat.of (↥𝒪[F])))}
    {z : Z ⟶ M.group} {j : J ⟶ M.group}

set_option linter.unusedSectionVars false in
/-- Transport a central product isogeny to the generic fibre of its target model. -/
theorem generic (hz : IsCentral z)
    (h : IsCentralIsogeny (prodHom z j (hz.commute_values j))) :
    IsCentralIsogeny (prodHom ((baseChange (Spec.algebraMap (↥𝒪[F]) F)).map z ≫ M.genericIso.hom)
      ((baseChange (Spec.algebraMap (↥𝒪[F]) F)).map j ≫ M.genericIso.hom)
      (((hz.baseChange (Spec.algebraMap (↥𝒪[F]) F)).comp_iso M.genericIso).commute_values _)) := by
  have h' := (isCentralIsogeny_baseChange_prodHom_iff (Spec.algebraMap (↥𝒪[F]) F) z j
    (hz.commute_values j) ((hz.baseChange (Spec.algebraMap (↥𝒪[F]) F)).commute_values _)).mp
      (h.baseChange _)
  rw [← prodHom_comp _ _ _ ((hz.baseChange (Spec.algebraMap (↥𝒪[F]) F)).commute_values _)]
  exact h'.comp_iso M.genericIso

/-- Replace the generic derived group by its simply connected cover. -/
theorem covered (hz : IsCentral z) (hzc : IsClosedSubgroup z)
    (hc : IsSimplyConnectedDerivedCover d π)
    (hj : IsDerivedSubgroup ((baseChange (Spec.algebraMap (↥𝒪[F]) F)).map j ≫ M.genericIso.hom))
    (h : IsCentralIsogeny (prodHom z j (hz.commute_values j))) :
    IsCentralIsogeny (prodHom ((baseChange (Spec.algebraMap (↥𝒪[F]) F)).map z ≫ M.genericIso.hom) (π ≫ d)
      (((hz.baseChange (Spec.algebraMap (↥𝒪[F]) F)).comp_iso M.genericIso).commute_values _)) := by
  let e := hc.isDerivedSubgroup.iso hj
  have hZ := (hz.baseChange (Spec.algebraMap (↥𝒪[F]) F)).comp_iso M.genericIso
  have := ((hzc.baseChange (Spec.algebraMap (↥𝒪[F]) F)).comp_iso M.genericIso).mono_overHom
  have h' := generic hz h
  rw [prodHom_eq_commutingSubgroupMultiplicationHom] at h'
  have hp := hc.isSimplyConnectedCover.isCentralIsogeny.comp_iso e
  have hh := ReductiveSimpleFactorDecomposition.isCentralIsogeny_prodHom_comp _ _ hZ _ h'
    _ hp (semisimplePerfect F H hc.isSimplyConnectedCover.isSimplyConnected.isSemisimple)
  dsimp only [e] at hh
  simp only [Category.assoc, hc.isDerivedSubgroup.iso_hom_comp hj] at hh
  exact hh

/-- The actual extension of the cover map and the central embedding multiply
into an integral isogeny. -/
theorem integral (hz : IsCentral z) (hZ : IsReductive Z)
    (hM : IsReductive M.group) (hN : IsReductive N.group)
    {i : H ⟶ G} (ih : N.Hom M i)
    (h : IsCentralIsogeny (prodHom ((baseChange (Spec.algebraMap (↥𝒪[F]) F)).map z ≫ M.genericIso.hom) i
      (((hz.baseChange (Spec.algebraMap (↥𝒪[F]) F)).comp_iso M.genericIso).commute_values _))) :
    IsIsogeny (prodHom z ih.hom (hz.commute_values _)) := by
  apply isIsogeny_of_generic F _ (hZ.tensor hN) hM
  suffices ht : IsCentralIsogeny
      ((baseChange (Spec.algebraMap (↥𝒪[F]) F)).map (prodHom z ih.hom (hz.commute_values _))) from
    ht.isIsogeny
  have hZ' := hz.baseChange (Spec.algebraMap (↥𝒪[F]) F)
  apply (isCentralIsogeny_baseChange_prodHom_iff _ _ _ _ (hZ'.commute_values _)).mpr
  apply (isCentralIsogeny_comp_iso_iff _ M.genericIso).mp
  rw [prodHom_comp _ _ _ _ ((hZ'.comp_iso M.genericIso).commute_values _), ih.generic_comm,
    ReductiveSimpleFactorDecomposition.prodHom_iso_comp _ (hZ'.comp_iso M.genericIso)]
  exact h.iso_comp _

/-- Simultaneous choice of the central torus, its integral model, the generic
central isogeny and the integral isogeny on the given models. -/
theorem exists_torus (hc : IsSimplyConnectedDerivedCover d π)
    (hM : IsReductive M.group) (hN : IsReductive N.group) (ih : N.Hom M (π ≫ d)) :
    ∃ (T : GroupScheme (Spec (CommRingCat.of F))) (t : T ⟶ G) (ht : IsCentral t),
      IsTorus T ∧ IsClosedSubgroup t ∧
      IsCentralIsogeny (prodHom t (π ≫ d) (ht.commute_values _)) ∧
      ∃ (O : LocalFieldIntegralModel F T) (it : O.Hom M t) (ht' : IsCentral it.hom),
        IsReductive O.group ∧ IsIsogeny (prodHom it.hom ih.hom (ht'.commute_values _)) := by
  obtain ⟨J, j, ⟨hj, hnj, hJ, hss, Q, q, hQ, hq⟩, -⟩ := relativeDerivedGroup _ M.group hM
  obtain ⟨⟨Z, z, hz⟩, hm⟩ := reductiveDerivedCentralIsogeny _ M.group hM
  have h := (hm _ j hj hnj hJ hss _ q hQ hq _ z hz.2.1 hz).1
  have hjη : IsDerivedSubgroup ((baseChange (Spec.algebraMap (↥𝒪[F]) F)).map j ≫ M.genericIso.hom) :=
    (isDerivedSubgroup_fieldFiber_of_semisimple_torusQuotient j hj hJ hss q hQ hq
      (Spec.algebraMap (↥𝒪[F]) F)).comp_iso_via_comap M.genericIso
  have hη := covered hz.2.1 hz.1 hc hjη h
  have hZ := hz.2.2.1.isReductive
  have := hZ.isAffineHom
  have := hZ.smooth
  let O : LocalFieldIntegralModel F ((baseChange (Spec.algebraMap (↥𝒪[F]) F)).obj Z) :=
    { group := Z, genericIso := Iso.refl _ }
  let it : O.Hom M ((baseChange (Spec.algebraMap (↥𝒪[F]) F)).map z ≫ M.genericIso.hom) :=
    ⟨z, (Category.id_comp _).symm⟩
  exact ⟨_, _, (hz.2.1.baseChange (Spec.algebraMap (↥𝒪[F]) F)).comp_iso M.genericIso,
    (hz.2.2.1.baseChange (Spec.algebraMap (↥𝒪[F]) F)).isTorus,
    (hz.1.baseChange (Spec.algebraMap (↥𝒪[F]) F)).comp_iso M.genericIso, hη, O, it, hz.2.1, hZ,
    integral hz.2.1 hZ hM hN ih hη⟩

end Langlands.GroupScheme.IntegralIsogeny
