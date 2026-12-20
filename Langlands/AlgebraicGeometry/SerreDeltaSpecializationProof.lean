import Langlands.AlgebraicGeometry.SerreDelta.Comparison
import Langlands.AlgebraicGeometry.CurveNormalizationProof
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.StalkEquivalence.FieldFiber
import WeilConjectures.AlgebraicGeometry.Regular
import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! # Specialization of Serre's delta for finite flat covers of curves -/

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.AlgebraicGeometry
open NormalizationModuli

/-- An individual normalization of a reduced projective curve over an algebraically
closed field is a simultaneous normalization over that field. -/
private theorem simultaneous_over_field {K : Type u} [Field K] [IsAlgClosed K]
    {X Z : Scheme.{u}} {p : X ⟶ Spec (.of K)} {ξ : Z ⟶ X}
    (hp : IsReducedCurveFamily p) (hξ : IsCurveNormalization ξ) :
    IsSimultaneousNormalization p ξ := by
  have hf (s : Spec (.of K)) : IsIso (p.fiberι s) := by
    have := isIso_fromSpecResidueField_of_field K s
    change IsIso (pullback.fst p ((Spec (.of K)).fromSpecResidueField s))
    infer_instance
  have := hp.1.isProper
  have : AlgebraicGeometry.IsNoetherian X := isNoetherian_of_locallyOfFiniteType p
  let s := IsLocalRing.closedPoint K
  obtain ⟨hr, hd⟩ := hp.2.2 s
  have : IsReduced X := isReduced_of_isOpenImmersion (inv (p.fiberι s))
  have hdim : topologicalKrullDim X ≤ 1 :=
    (inv (p.fiberι s)).topologicalKrullDim_le_of_locallyQuasiFinite.trans_eq hd
  obtain ⟨hfin, hn, hb⟩ := (curveNormalization X Z ξ).1.mp hξ
  have : AlgebraicGeometry.IsNoetherian Z := isNoetherian_of_locallyOfFiniteType ξ
  have : IsRegular Z := IsRegular.of_isIntegrallyClosed_stalk
    (fun z => ⟨hn.stalk_isDomain z, hn.stalk_normal z⟩)
    (ξ.topologicalKrullDim_le_of_locallyQuasiFinite.trans hdim)
  obtain ⟨U, hu, -, hi⟩ := hξ.2.2
  exact ⟨inferInstance, hb, inferInstance, smooth_of_isRegular _, U, hi,
    fun t => hu.preimage (p.fiberι t).isOpenEmbedding.isOpenMap⟩

/-- Under specialization of geometric fibres, Serre's additive normalization defect
can only increase. -/
theorem serreDeltaSpecialization : SerreDeltaSpecializationStatement.{u} := by
  intro A X Y _ q x h K L _ _ _ _ a b Z W ξ η hξ hη hs
  have : Smooth x := h.2.1
  have := LocallyOfFiniteType.isLocallyNoetherian x
  have : IsFinite q := h.2.2.2.1
  have : Flat q := h.2.2.2.2.1
  have := hξ.1
  have := hη.1
  obtain ⟨D, hD, -⟩ := existsUnique_discriminantDivisor h
  have hd : IsFiniteRelativeDivisor x D := by simpa using hD.power one_ne_zero
  exact SerreDelta.specialization_of_bound (hd.cover q) (hD.admitsBound h)
    (simultaneous_over_field (h.reducedCurveFamily a) hξ)
    (simultaneous_over_field (h.reducedCurveFamily b) hη) hs

end Langlands.AlgebraicGeometry
