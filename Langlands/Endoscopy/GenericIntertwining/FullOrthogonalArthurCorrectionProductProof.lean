import Langlands.Endoscopy.GenericIntertwining.FullOrthogonalArthurCorrectionProductStatement
import Langlands.Endoscopy.GenericIntertwining.ClassicalProductProof
import Langlands.Endoscopy.GenericIntertwining.FullOrthogonalNormalizedConjugationProof
import Langlands.Endoscopy.GenericIntertwining.ArthurCorrectionProductInputs
import Langlands.Endoscopy.GenericIntertwining.PadicArthurInversionsProof

/-! # Products of Arthur's normalized Weyl operators on `O_{2m+2}`

We apply `classicalProduct` using `Rπ.MultiplicativeOn` at the three parabolics
`D`, `r̃⁻¹D'r̃` and `t̃⁻¹D''t̃` of `P(M)` and `fullOrthogonalNormalizedConjugation` for
the lift `r`. The central character hypothesis passes from `π` to its unramified twists
because the elements `y(-1)` have order dividing two.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ArthurNormalization Correspondence
open ClassicalTits.Even (fullParabolic fullLevel)
open _root_.Langlands.LocalFactor
open LocalFactor.PadicAbelian
open scoped Classical Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints
  Langlands.Endoscopy.ClassicalTits.Even.PadicFull

universe u v w y

/-- AGIKMS v3 Proposition 1.7.2 on the full orthogonal group `O_{2m+2}` for Tits corrections and
Arthur's normalized same-Levi operators at `s₀`, given their multiplicativity on `P(M)`, from the
compatibility of these operators with conjugation by Tits lifts in `K`. -/
theorem fullOrthogonalArthurCorrectionProduct_of_normalizedConjugation
    (hconj : FullOrthogonalNormalizedConjugationStatement.{u, v, w, y}) :
    FullOrthogonalArthurCorrectionProductStatement.{u, v, w, y} := by
  intro hf p _ F ψ C ψF μF N m d f₁ f₂ f₃ L _ _ _ ρ hρ wt pair cont K hL w w' hw P x c A R
    hP hR J h r s t q hread V _ _ π Jπ Jπ' s₀ hKc hKo hrK hIw hadm hirr hcent hJm hJr hJm' hJr'
    Rπ Rπ' hmult B
  let _ := PadicClassical.baseAlgebra F F.Carrier
  let _ : Algebra (baseExtension F).field L :=
    ((algebraMap F.Carrier L).comp (algebraMap (baseExtension F).field F.Carrier)).toAlgebra
  have hc := hconj hf F m d f₁ f₂ μF N L ρ hρ wt pair cont w r K π Jπ Jπ' s₀ hread
    (fun z => center_iff hw (Function.LeftInverse.injective (Signed.inverse_act_act w))
      w.dotProduct_act z) hKc hKo hrK hIw hadm hirr hJm hJr hJm' hJr'
  have hr := arrow_parabolics (fun e => fullParabolic hf F e) f₁ f₂ r
  have ht := arrow_parabolics (fun e => fullParabolic hf F e) f₁ f₃ t
  exact classicalProduct.{u, v, w, u, y} F C.e C.ε C.system (baseExtension F) ψ C.μ C.w C.neg
    C.Φ (fullLevel f₁ ρ) (fullLevel f₂ ρ) (fullLevel f₃ ρ) hL w w' P x c A R hP hR J h q
    (unramifiedTwist π (fullOrthogonalBlockValuation hf F f₁)
      ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) s₀) Rπ Rπ'
    (fun y v => (unramifiedTwist_eval_neg_one h π _ _ s₀ y v).trans (hcent y v))
    (hmult _ hr.1 _ hr.2 _ ht.2)
    (hc r.pullback t.pullback _ s.pullback r.transports_pullback q.p.transports_pullback)

/-- The Tits-corrected product formula for Arthur's normalized Weyl operators on the
full orthogonal group, assuming multiplicativity of the same-Levi family. -/
theorem fullOrthogonalArthurCorrectionProduct :
    FullOrthogonalArthurCorrectionProductStatement.{u, v, w, y} :=
  fullOrthogonalArthurCorrectionProduct_of_normalizedConjugation
    fullOrthogonalNormalizedConjugation

end Langlands.Endoscopy.GenericIntertwining
