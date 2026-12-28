import Langlands.Endoscopy.GenericIntertwining.SplitBCArthurCorrectionProductStatement
import Langlands.Endoscopy.GenericIntertwining.ClassicalProductProof
import Langlands.Endoscopy.GenericIntertwining.ArthurCorrectionProductInputs
import Langlands.Endoscopy.GenericIntertwining.PadicArthurInversionsProof
import Langlands.Endoscopy.GenericIntertwining.SplitBCNormalizedConjugationProof

/-! # Products of Arthur's normalized Weyl operators on `Sp_{2n}` and `SO_{2n+1}`

`SplitBCArthurCorrectionProductStatement` follows from `classicalProduct` using two
same-Levi identities. The multiplicativity instance comes from the hypothesis
`Rπ.MultiplicativeOn` at the three parabolics `D`, `r̃⁻¹D'r̃` and `t̃⁻¹D''t̃` of `P(M)`, and
the conjugation instance from `splitBCNormalizedConjugation`. The central character
hypothesis passes from `π` to its unramified twists because the elements `y(-1)` have order
dividing two.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight Correspondence ArthurNormalization
open scoped Classical Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.SplitBC.PadicPoints

universe u v y

/-- AGIKMS v3 Proposition 1.7.2 on `Sp_{2n}` and `SO_{2n+1}` for Tits corrections and Arthur's
normalized same-Levi operators at `s₀`, given their multiplicativity on `P(M)`, from the
compatibility of these operators with conjugation by Tits lifts in `K`. -/
theorem splitBCArthurCorrectionProduct_of_normalizedConjugation
    (hconj : SplitBCNormalizedConjugationStatement.{u, v, y}) :
    SplitBCArthurCorrectionProductStatement.{u, v, y} := by
  intro p _ F ψ C ψF μF N b n c₁ c₂ c₃ wt pair cont K hL w w' hw P x c A R hP hR J h
    r s t q hread V _ _ π Jπ Jπ' s₀ hKc hKo hrK hIw hadm hirr hcent hJm hJr hJm' hJr'
    Rπ Rπ' hmult B
  let _ := PadicClassical.baseAlgebra F F.Carrier
  have hc := hconj F b n c₁ c₂ μF N wt pair cont w r K π Jπ Jπ' s₀ hread
    (center_iff hw (Function.LeftInverse.injective (Signed.inverse_act_act w)) w.dotProduct_act)
    hKc hKo hrK hIw hadm hirr hJm hJr hJm' hJr'
  have hr := arrow_parabolics (fun d => SplitBC.standardParabolic (b := b) F d) c₁ c₂ r
  have ht := arrow_parabolics (fun d => SplitBC.standardParabolic (b := b) F d) c₁ c₃ t
  exact classicalProduct.{u, v, u, u, y} F C.e C.ε C.system (baseExtension F) ψ C.μ C.w C.neg
    C.Φ (BC.level b c₁) (BC.level b c₂) (BC.level b c₃) hL w w' P x c A R hP hR J h q
    (unramifiedTwist π (splitBCBlockValuation F b c₁)
      ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) s₀) Rπ Rπ'
    (fun y v => (unramifiedTwist_eval_neg_one h π _ _ s₀ y v).trans (hcent y v))
    (hmult _ hr.1 _ hr.2 _ ht.2)
    (hc r.pullback t.pullback _ s.pullback r.transports_pullback q.p.transports_pullback)

/-- AGIKMS v3 Proposition 1.7.2 in the split symplectic and odd special orthogonal
cases, assuming multiplicativity of Arthur's normalized family on `P(M)` at `s₀`. -/
theorem splitBCArthurCorrectionProduct : SplitBCArthurCorrectionProductStatement.{u, v, y} :=
  splitBCArthurCorrectionProduct_of_normalizedConjugation splitBCNormalizedConjugation.{u, v, y}

end Langlands.Endoscopy.GenericIntertwining
