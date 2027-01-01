import Langlands.GroupScheme.DerivedCoverRankStatement
import Langlands.GroupScheme.Adjoint.ExistenceProof
import Langlands.GroupScheme.Adjoint.QuasiSplitProof
import Langlands.GroupScheme.CentralIsogeny.QuasiSplitLift
import Langlands.GroupScheme.CentralSurjection.DerivedMap
import Langlands.GroupScheme.Derived.CentralSplitTorusProductProof
import Langlands.GroupScheme.Derived.SemisimpleProof
import Langlands.GroupScheme.Derived.SemisimplePerfectProof
import Langlands.GroupScheme.Rational.CentralIsogenySplitRank
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof
import Langlands.GroupScheme.Rational.QuasiSplitAdaptedSplitTorus
import Langlands.GroupScheme.Rational.RelativeRankAssembly
import Langlands.GroupScheme.Rational.SplitComponentProof
import Langlands.GroupScheme.Rational.SplitTorusFactorization
import Langlands.GroupScheme.SimplyConnected.DerivedCoverSplitTorusProof

/-! # Splitting off the center in the rank formula -/

universe u
open CategoryTheory AlgebraicGeometry CategoryTheory.MonoidalCategory

namespace Langlands.GroupScheme

namespace DerivedCoverRank

variable {k : Type u} [Field k] {G D C Z : GroupScheme (Spec (CommRingCat.of k))}
  {d : D ⟶ G} {p : C ⟶ D} {z : Z ⟶ G}

private theorem center_rank [IsAffineHom G.X.hom] (hz : IsSchemeTheoreticCenter z)
    {A : CommGroupScheme (Spec (CommRingCat.of k))} {a : A.toGrp ⟶ G}
    (ha : IsSplitComponent a) : splitRank Z = splitRank A.toGrp := by
  apply le_antisymm
  · refine iSup_le fun I => iSup_le fun _ => iSup_le fun t => iSup_le fun ht => ?_
    obtain ⟨f, hf⟩ := ha.exists_factor (isSplitTorus_splitTorus I) (hz.isCentral.comp t)
    apply card_le_splitRank I f
    exact IsClosedSubgroup.of_comp ha.1.1.2 (hf.symm ▸ ht.comp hz.1)
  · let b := hz.isRepresentedBy.factorHom a ((isCentral_iff_range_le_center a).1 ha.1.2)
    have hb : b ≫ z = a := hz.isRepresentedBy.factorHom_comp _ _
    apply splitRank_le_of_isClosedSubgroup b
    exact IsClosedSubgroup.of_comp hz.1 (hb.symm ▸ ha.1.1.2)

private theorem tensor_rank {H : GroupScheme (Spec (CommRingCat.of k))}
    (hG : IsSplitTorus G) (hH : IsSplitTorus H) :
    splitRank (G ⊗ H) = splitRank G + splitRank H := by
  obtain ⟨I, hI, ⟨e⟩⟩ := hG
  obtain ⟨J, hJ, ⟨f⟩⟩ := hH
  rw [splitRank_eq_of_splitIso (I ⊕ J) ((e ⊗ᵢ f) ≪≫ splitTorus.prodIso I J),
    splitRank_eq_of_splitIso I e, splitRank_eq_of_splitIso J f, Nat.card_sum, Nat.cast_add]

private theorem cover_quasiSplit (h : IsSimplyConnectedDerivedCover d p)
    (hqs : IsQuasiSplit G) : IsQuasiSplit C := by
  have hG := h.isConnectedReductive
  have hD := (derivedSubgroupSemisimple k G D d hG h.isDerivedSubgroup).isConnectedReductive
  have hC := h.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  obtain ⟨A, q, hq⟩ := adjointQuotientExistence k G hG
  have hA := hq.isAdjoint.isSemisimple
  have hid : IsDerivedSubgroup (𝟙 A) :=
    ⟨(derivedSubgroup_total_admissible A).1,
      (SubgroupFunctor.range_id A).trans (semisimplePerfect k A hA).symm⟩
  have : Surjective q.hom.hom.left := hq.surjective
  have hdq : IsCentralIsogeny (d ≫ q) := by
    have hd : d ≫ q = h.isDerivedSubgroup.map hid q := by
      simpa only [Category.comp_id] using (h.isDerivedSubgroup.map_comp hid q).symm
    rw [hd]
    exact h.isDerivedSubgroup.isCentralIsogeny_map hid q hG hA.isConnectedReductive
      hq.kernelCenter.isCentral
  exact centralIsogenyQuasiSplitLift k C D p h.isSimplyConnectedCover.isCentralIsogeny hC
    (centralIsogenyQuasiSplitLift k D A (d ≫ q) hdq hD
      (adjointQuotientQuasiSplitStatement k G A q hq hqs))

end DerivedCoverRank

open DerivedCoverRank

/-- A maximal split torus is isogenous to the product of the derived and
central split tori. Lift quasi-splitness from the adjoint quotient. -/
theorem derivedCoverRank : DerivedCoverRankStatement.{u} := by
  intro k _ G D C Z d p z h hz
  refine ⟨?_, cover_quasiSplit h⟩
  have hG := h.isConnectedReductive
  have hD := (derivedSubgroupSemisimple k G D d hG h.isDerivedSubgroup).isConnectedReductive
  have hC := h.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : Smooth G.X.hom := hG.smooth
  let : IsAffineHom D.X.hom := hD.isAffineHom
  let : IsAffineHom C.X.hom := hC.isAffineHom
  obtain ⟨S, i, hi, _, _, _⟩ :=
    exists_maximalSplitTorus_through_cocharacter (Dynamic.trivialCocharacter G)
  obtain ⟨T, j, e, hj, he, hcomp, _⟩ :=
    simplyConnectedDerivedCoverSplitTorus k G D C d p h S i hi
  obtain ⟨A, a, ha⟩ := (splitComponentStatement k G hG).1
  obtain ⟨c, hc⟩ := hi.exists_factor_of_commute ha.1.1.1 a (ha.1.2.commute_values i)
  have hprod := derivedCentralSplitTorusProduct k G D d hG h.isDerivedSubgroup S T A i j e a
    (Additive.ofMul c) hi hj he hcomp ha hc
  let : IsAffineHom (T.toGrp ⊗ A.toGrp).X.hom := (hj.1.1.tensor ha.1.1.1).isAffineHom
  let : IsAffineHom S.toGrp.X.hom := hi.1.1.isAffineHom
  rw [center_rank hz ha, h.isSimplyConnectedCover.isCentralIsogeny.splitRank_eq,
    splitRank_eq_splitTorusRank_of_conjugacyStatement maximalSplitTorusConjugacy hG i hi,
    splitRank_eq_splitTorusRank_of_conjugacyStatement maximalSplitTorusConjugacy hD j hj,
    ← hi.1.1.splitRank_eq_splitTorusRank, ← hj.1.1.splitRank_eq_splitTorusRank,
    ← hprod.splitRank_eq, tensor_rank hj.1.1 ha.1.1.1]

end Langlands.GroupScheme
