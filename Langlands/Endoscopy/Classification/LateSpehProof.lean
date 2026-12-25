import Langlands.Endoscopy.Classification.LateSpeh
import Langlands.Representation.Classification.SpehExistenceProof
import Langlands.Representation.Classification.SpehUnitarizabilityProof
import Langlands.Representation.NormalizedIntertwining.CocycleEssentialStrip
import Langlands.Representation.Unitary.Restriction

/-! # Unitarity of the assigned general linear blocks -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Classification

universe u v w i g r o f h

theorem lateSpeh : LateSpehStatement.{u,v,w,i,g,r,o,f,h} := by
  intro W _ _ K B T p _ F
  have hu : ∀ b, T.SpehQuotient.{u,v,w,i,g,r,o,f,h} F b →
      (T.group (B.C.dim b)).Unitary (T.rep b) := by
    intro b hb
    let A := F.canonicalTopologicalData
    let := A.topology
    obtain ⟨d, π, g, _, _, hi, hsq, hquot, ⟨e⟩⟩ := hb
    have hd : d.IsDiscreteSeries :=
      ⟨hi, NormalizedIntertwining.isUnitarizable_of_isSquareIntegrable_of_isIrreducible
        A d.delta.representation hsq hi, hsq⟩
    obtain ⟨σ, hσ⟩ := spehExistenceUniqueness.{f,h} F A d hd
    obtain ⟨i⟩ := hσ.2.2 π hquot
    have hπ : IsUnitarizable π.representation :=
      (isUnitarizable_iff_of_equiv (SmoothRep.equivOfIso i)).mpr
        (spehUnitarizability.{f,h} F A d hd σ hσ)
    exact (isUnitarizable_iff_of_equiv e).mpr (hπ.comp g.toMulEquiv.toMonoidHom)
  refine ⟨hu, ?_⟩
  rintro x hx ⟨q, P, hn, ha⟩
  exact ⟨q, P, hn, fun l => hu _ (hx q l (q.gl_smaller l)), ha⟩

end Langlands.Endoscopy.Classification
