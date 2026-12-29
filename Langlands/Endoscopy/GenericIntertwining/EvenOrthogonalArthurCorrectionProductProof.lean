import Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalArthurCorrectionProductStatement
import Langlands.Endoscopy.GenericIntertwining.ClassicalProductProof
import Langlands.Endoscopy.GenericIntertwining.ArthurCorrectionProductInputs
import Langlands.Endoscopy.GenericIntertwining.PadicArthurInversionsProof
import Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalNormalizedConjugationProof

/-! # Products of Arthur's normalized Weyl operators on quasi-split `SO_{2m+2}`

`EvenOrthogonalArthurCorrectionProductStatement` follows from `classicalProduct` using two
same-Levi identities. The multiplicativity instance comes from the hypothesis
`Rπ.MultiplicativeOn` at the three parabolics `D`, `r̃⁻¹D'r̃` and `t̃⁻¹D''t̃` of `P(M)`, and
the conjugation instance from `evenOrthogonalNormalizedConjugation`. The central character
hypothesis passes from `π` to its unramified twists because the elements `y(-1)` have order
dividing two.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight Correspondence ArthurNormalization
open scoped Classical Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u v w y

/-- AGIKMS v3 Proposition 1.7.2 on quasi-split `SO_{2m+2}` for Tits corrections and Arthur's
normalized same-Levi operators at `s₀`, given their multiplicativity on `P(M)`, from the
compatibility of these operators with conjugation by Tits lifts in `K`. -/
theorem evenOrthogonalArthurCorrectionProduct_of_normalizedConjugation
    (hconj : EvenOrthogonalNormalizedConjugationStatement.{u, v, w, y}) :
    EvenOrthogonalArthurCorrectionProductStatement.{u, v, w, y} := by
  intro p _ F ψ C ψF μF N m d f₁ f₂ f₃ L _ _ _ ρ hρ wt pair cont K hL w w' hw P x c A R hP hR
    J h r s t q hread V _ _ π Jπ Jπ' s₀ hKc hKo hrK hIw hadm hirr hcent hJm hJr hJm' hJr'
    Rπ Rπ' hmult B
  let _ := PadicClassical.baseAlgebra F F.Carrier
  let _ : Algebra (baseExtension F).field L :=
    ((algebraMap F.Carrier L).comp (algebraMap (baseExtension F).field F.Carrier)).toAlgebra
  have hc := hconj F m d f₁ f₂ μF N L ρ hρ wt pair cont w r K π Jπ Jπ' s₀ hread
    (center_iff hw (Function.LeftInverse.injective (Signed.inverse_act_act w)) w.dotProduct_act)
    hKc hKo hrK hIw hadm hirr hJm hJr hJm' hJr'
  have hr := arrow_parabolics (fun e => EvenOrthogonal.MatrixModel.standardParabolic F e) f₁ f₂ r
  have ht := arrow_parabolics (fun e => EvenOrthogonal.MatrixModel.standardParabolic F e) f₁ f₃ t
  exact classicalProduct.{u, v, w, u, y} F C.e C.ε C.system (baseExtension F) ψ C.μ C.w C.neg
    C.Φ (Even.level f₁ ρ) (Even.level f₂ ρ) (Even.level f₃ ρ) hL w w' P x c A R hP hR J h q
    (unramifiedTwist π (evenOrthogonalBlockValuation F f₁)
      ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) s₀) Rπ Rπ'
    (fun y v => (unramifiedTwist_eval_neg_one h π _ _ s₀ y v).trans (hcent y v))
    (hmult _ hr.1 _ hr.2 _ ht.2)
    (hc r.pullback t.pullback _ s.pullback r.transports_pullback q.p.transports_pullback)

/-- AGIKMS v3 Proposition 1.7.2 on quasi-split `SO_{2m+2}` for Tits corrections, assuming
multiplicativity of Arthur's normalized same-Levi family on `P(M)` at `s₀`. -/
theorem evenOrthogonalArthurCorrectionProduct :
    EvenOrthogonalArthurCorrectionProductStatement.{u, v, w, y} :=
  evenOrthogonalArthurCorrectionProduct_of_normalizedConjugation
    evenOrthogonalNormalizedConjugation.{u, v, w, y}

end Langlands.Endoscopy.GenericIntertwining
