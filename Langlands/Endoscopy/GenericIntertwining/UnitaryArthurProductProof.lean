import Langlands.Endoscopy.GenericIntertwining.UnitaryArthurProductStatement
import Langlands.Endoscopy.GenericIntertwining.ClassicalModelProductProof
import Langlands.Endoscopy.GenericIntertwining.UnitaryNormalizedConjugationProof
import Langlands.Endoscopy.GenericIntertwining.PadicArthurInversionsProof
import Langlands.Correspondence.HenniartUnramified.Extension

/-! # Proposition 1.7.2 of AGIKMS v3 for Arthur's normalized operators on quasi-split unitary groups

The unitary conjunct of `classicalModelProduct` applies to the unramified twist at `s₀`.
Its two same-Levi identities follow from the multiplicativity hypothesis at three
members of `P(M)` and `unitaryNormalizedConjugation` at the pullbacks of the lifts.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ArthurNormalization Correspondence
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

universe u v w a y

/-- Apply the unitary product formula to the twist at `s₀` using normalized conjugation. -/
theorem unitaryArthurProduct : UnitaryArthurProductStatement.{u, v, w, a, y} := by
  intro p _ F E₀ _ _ _ ψ C ψF μF N b n c₁ c₂ c₃ wt pair cont K hForm w w' hw hw' hlin hrel
    hrel' P x c A R hP hA S hS m φ hφ ρ ξ τ Mo hs J hJp hJpin hJs hJt r s t hr hs' ht pr V _ _ π
    Jπ Jπ' s₀ hKc hKo hrK hIw hadm hirr hocc hmer hreal hmer' hreal' Rπ Rπ' hmult
  have hirr₀ := FiniteRepresentation.SplitDegree.isIrreducible_twist
    (unramifiedCharacter (unitaryBlockValuation F E₀ b c₁)
      ((PadicField.canonicalTopologicalData E₀).residueCardinality : ℝ) s₀) π hirr
  have hconj := unitaryNormalizedConjugation F E₀ b n c₁ c₂ μF N wt pair cont w r K π Jπ Jπ'
    s₀ hlin hr.1 hP.step₁.center hKc hKo hrK hIw hadm hirr hmer hreal hmer' hreal'
  obtain ⟨hD, hrm⟩ := arrow_parabolics
    (fun d => QuasiSplitUnitary.standardParabolic F E₀ b d) c₁ c₂ r
  obtain ⟨_, htm⟩ := arrow_parabolics
    (fun d => QuasiSplitUnitary.standardParabolic F E₀ b d) c₁ c₃ t
  let _ := PadicClassical.baseAlgebra F F.Carrier
  exact (classicalModelProduct.{u,v,a,u,w,y} F (baseExtension F) ψ C).2.1
    F E₀ b n c₁ c₂ c₃ hForm w w' hw hw' hrel hrel'
    P x c A R hP hA S hS φ hφ ρ ξ τ Mo hs J hJp hJpin hJs hJt r s t hr hs' ht pr _ hirr₀ hocc
    Rπ Rπ' (hmult _ hD _ hrm _ htm)
    (hconj r.pullback t.pullback (QuasiSplitUnitary.standardParabolic F E₀ b c₂).toLevi
      s.pullback r.transports_pullback pr.transports_pullback)

end Langlands.Endoscopy.GenericIntertwining
