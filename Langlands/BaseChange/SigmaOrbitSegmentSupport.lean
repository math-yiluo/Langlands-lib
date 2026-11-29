import Langlands.BaseChange.SigmaOrbitProductSupport
import Langlands.Representation.Classification.SegmentEssentialSquareIntegrableClassificationProof
import Langlands.Representation.Classification.SegmentSpecialParameterUniquenessProof
import Langlands.Representation.Classification.SquareIntegrableUnitarityProof

/-! # The segment start in the support of a σ-orbit product -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear Classification PadicField.TopologicalData

universe u v z

variable {F : Type u} [Field F] [TopologicalSpace F]
  {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p}
  (T : E.TopologicalData) [Algebra F E.Carrier]

/-- The segment start of a square-integrable seed belongs to the supplied
supercuspidal support of its irreducible orbit product. -/
def SigmaOrbitSegmentSupportStatement : Prop :=
  letI := T.topology
  letI := T.valuativeRel
  letI := T.localField
  ∀ [IsModuleTopology F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier)
    {t m n : ℕ}, 0 < t → ∀ (hm : 0 < m) (hrank : t * m = n)
    (Q : SmoothRep.{0,v,z} ℂ (GeneralLinear m E.Carrier))
    (P : SmoothRep.{0,v,z} ℂ (GeneralLinear n E.Carrier)),
    Q.IsIrreducible → T.IsSquareIntegrable Q.representation → P.IsIrreducible →
    Nonempty (P.representation.Equiv ((sigmaOrbitProduct σ t hm Q.representation).comp
      (reindex (R := E.Carrier) (finCongr hrank)).symm.toMonoidHom)) →
    ∀ s : Multiset (CuspidalDatum.{max v z,v} T),
      T.IsSupercuspidalSupport P.universeLift.{v} s →
      ∃ (Δ : T.Segment.{max v z,v}) (h : Δ.degree = m),
        T.IsSegmentHead Δ (h.symm ▸ Q.universeLift.{v}) ∧ Δ.base ∈ s

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 600000 in
theorem sigmaOrbitSegmentSupport : SigmaOrbitSegmentSupportStatement.{u,v,z} (F := F) T := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro _ σ t m n ht hm hrank Q P hQi hQsq hPi hOrbit s hs
  let Q' := Q.universeLift.{v}
  have hQsq' := (T.isSquareIntegrable_iff_of_equiv Q.universeLiftEquiv.{v}).mp hQsq
  obtain ⟨Δ, h, hHead⟩ := (segmentEssentialSquareIntegrableClassification.{v,z}
    E T m hm Q' (Q.isIrreducible_universeLift_iff.mpr hQi)).mp
      hQsq'.isEssentiallySquareIntegrable
  have hSupport : T.IsSupercuspidalSupport Q' Δ.cuspidalContent := by
    have hs' := segmentQuotientCuspidalSupport E T Δ (h.symm ▸ Q') hHead.isSegmentQuotient
    cases h
    exact hs'
  have hQu := glSquareIntegrableUnitarity p E T m hm Q Q.representation hQi hQsq
  obtain ⟨s', hle, hs'⟩ := sigmaOrbitProductSupport.{u,v,z} (F := F) T σ ht hm hrank
    Q P hQi hQu hOrbit Δ.cuspidalContent hSupport
  have hn : 0 < n := hrank ▸ Nat.mul_pos ht hm
  have hEq := glSupercuspidalSupportUniqueness.{max v z,v} p E T n hn P.universeLift.{v}
    (P.isIrreducible_universeLift_iff.mpr hPi) s' s hs' hs
  refine ⟨Δ, h, hHead, Multiset.mem_of_le (hEq ▸ hle) ?_⟩
  exact (Segment.mem_cuspidalContent Δ Δ.base).mpr Δ.base_mem_support

end Langlands.BaseChange
