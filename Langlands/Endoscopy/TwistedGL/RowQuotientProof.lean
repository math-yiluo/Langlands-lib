import Langlands.Endoscopy.TwistedGL.StandardQuotient
import Langlands.Representation.NormalizedIntertwining.SegmentRunMergeFactor
import Langlands.Representation.NormalizedIntertwining.TemperedHolomorphyProof

/-! # Factorization of the normalized operator through the induced row images -/

namespace Langlands.Endoscopy.TwistedGL

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining

universe uF uV

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
/-- The row quotients and inclusions realize the block-diagonal normalized value
at every complex shift of the rows, as in the image construction of AGIKMS §3.3. -/
theorem rowQuotientFactorization : RowQuotientStatement.{uF, uV} := by
  intro p hp F ψ ν N B S δ σ v hδ hv
  constructor
  · have hr (g : Fin B.length) : IsNormalizedHolomorphicAt F ψ ν (σ g) (δ g)
        (fun j => (v g j : ℂ)) := by
      refine (temperedHolomorphy.{uF, uV} p F ψ ν _ (S g) (δ g) (hδ g) (σ g)
        (fun j => (v g j : ℂ)) ?_).1
      intro ij hij
      have hlt := ((mem_permutationInversions_iff _ _ _).mp hij).1
      rw [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
      exact sub_nonneg.mpr (hv g hlt.le)
    exact ⟨fun g => (hr g).choose, fun g => (hr g).choose_spec⟩
  intro Q hQ t
  let := F.canonicalTopologicalData.topology
  refine ⟨reversalQuot_surjective.{uF, uV} F.canonicalTopologicalData B S δ σ v Q t,
    reversalEmb_injective.{uF, uV} F.canonicalTopologicalData B S δ σ v Q t, ?_⟩
  have hadm := fun g j => And.intro (hδ g j).1 (hδ g j).2.1
  have hnorm := fun g => (hQ g).1
  have hreg := fun g => (hQ g).2
  obtain ⟨P, hP, hPt⟩ := exists_blockDiagonal_regular.{uF, uV} ψ ν B S δ σ v
    hadm Q hnorm hreg t
  refine ⟨P, hP, hPt, ?_⟩
  let e := refinementSourceEquiv F.canonicalTopologicalData B S
    (refinedBlocks F.canonicalTopologicalData B S δ v) δ v t (fun _ => Iso.refl _)
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  have hx := blockDiagonal_value_localImage.{uF, uV} ψ ν B S δ σ v
    hadm Q hnorm hreg P hP t hPt (e.symm x)
  exact hx.symm.trans (congrArg (P.value (flatParameter B S (shiftedInner B S v t)))
    (e.apply_symm_apply x))

end Langlands.Endoscopy.TwistedGL
