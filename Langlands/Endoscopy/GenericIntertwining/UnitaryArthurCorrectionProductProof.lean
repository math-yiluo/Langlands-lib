import Langlands.Endoscopy.GenericIntertwining.UnitaryArthurCorrectionProductStatement
import Langlands.Endoscopy.GenericIntertwining.ClassicalProductProof
import Langlands.Endoscopy.GenericIntertwining.ArthurCorrectionProductInputs
import Langlands.Endoscopy.GenericIntertwining.PadicArthurInversionsProof
import Langlands.Endoscopy.GenericIntertwining.UnitaryNormalizedConjugationProof

/-! # Products of Arthur's normalized Weyl operators on quasi-split unitary groups

We apply `classicalProduct` using `Rπ.MultiplicativeOn` at the three parabolics
`D`, `r̃⁻¹D'r̃` and `t̃⁻¹D''t̃` of `P(M)` and `unitaryNormalizedConjugation` for the first
lift. The central character hypothesis passes from `π` to its unramified twists
because the elements `y(-1)` have order dividing two.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight Correspondence ArthurNormalization
open scoped Classical Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.SplitBC.PadicPoints Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

universe u v w y

/-- Proposition 1.7.2 of AGIKMS v3 on quasi-split unitary groups for Tits corrections and
Arthur's normalized same-Levi operators at `s₀`, given their multiplicativity on `P(M)`, from
the compatibility of these operators with conjugation by Tits lifts in `K`. -/
theorem unitaryArthurCorrectionProduct_of_normalizedConjugation
    (hconj : UnitaryNormalizedConjugationStatement.{u, v, w, y}) :
    UnitaryArthurCorrectionProductStatement.{u, v, w, y} := by
  intro p _ F E₀ _ _ _ ψ C ψF μF N b n c₁ c₂ c₃ wt pair cont K hL w w' hw hrel P x c A R
    hP hR J h r s t q hread V _ _ π Jπ Jπ' s₀ hKc hKo hrK hIw hadm hirr hcent
    hJm hJr hJm' hJr' Rπ Rπ' hmult B
  let _ := PadicClassical.baseAlgebra F F.Carrier
  let _ : Algebra (baseExtension F).field E₀.Carrier :=
    ((algebraMap F.Carrier E₀.Carrier).comp
      (algebraMap (baseExtension F).field F.Carrier)).toAlgebra
  have hc := hconj F E₀ b n c₁ c₂ μF N wt pair cont w r K π Jπ Jπ' s₀ hw hread
    (fun z => center_iff hrel (Function.LeftInverse.injective (Signed.inverse_act_act w))
      w.dotProduct_act z)
    hKc hKo hrK hIw hadm hirr hJm hJr hJm' hJr'
  have hr := arrow_parabolics (fun d => QuasiSplitUnitary.standardParabolic F E₀ b d) c₁ c₂ r
  have ht := arrow_parabolics (fun d => QuasiSplitUnitary.standardParabolic F E₀ b d) c₁ c₃ t
  exact classicalProduct F C.e C.ε C.system (baseExtension F) ψ C.μ C.w C.neg C.Φ
    (Unitary.level b c₁) (Unitary.level b c₂) (Unitary.level b c₃) hL w w' P x c A R hP hR J
    h q
    (unramifiedTwist π (unitaryBlockValuation F E₀ b c₁)
      ((PadicField.canonicalTopologicalData E₀).residueCardinality : ℝ) s₀) Rπ Rπ'
    (fun y v => (unramifiedTwist_eval_neg_one h π _ _ s₀ y v).trans (hcent y v))
    (hmult _ hr.1 _ hr.2 _ ht.2)
    (hc r.pullback t.pullback _ s.pullback r.transports_pullback q.p.transports_pullback)

/-- AGIKMS v3, Proposition 1.7.2 for quasi-split unitary groups with Tits corrections,
assuming multiplicativity of Arthur's normalized same-Levi operators at `s₀`. -/
theorem unitaryArthurCorrectionProduct : UnitaryArthurCorrectionProductStatement.{u, v, w, y} :=
  unitaryArthurCorrectionProduct_of_normalizedConjugation unitaryNormalizedConjugation.{u, v, w, y}

end Langlands.Endoscopy.GenericIntertwining
