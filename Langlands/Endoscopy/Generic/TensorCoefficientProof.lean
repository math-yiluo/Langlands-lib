import Langlands.Endoscopy.Generic.TensorCoefficient
import Langlands.Endoscopy.Generic.TensorGermProof
import Langlands.Endoscopy.Generic.ProductProof
import Langlands.Endoscopy.Tempered.OrdinaryCoefficientProof

/-! # Computing regular coefficients one factor at a time -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered Whittaker

universe g h i j v w o p k l r s

/-- Use the two ordinary lattice tests and factor the product Whittaker space. -/
theorem tensorCoefficient : TensorCoefficientStatement.{g,h,i,j,v,w,o,p,k,l,r,s} := by
  intro F _ _ _ _ _ ψ G _ _ _ _ _ _ _ _ _ μ _ _ _ H _ _ _ _ _ _ _ _ _ ν _ _ _
    I J π σ adm irr O P _ _ A B
  obtain ⟨hs, hn, d, hd, h⟩ := tensorGerm ψ μ ν π σ adm irr A B
  refine ⟨⟨hs, hn, d, hd, h⟩, ?_⟩
  rintro a b U N χ ξ ⟨ra, la, wa, ma⟩ ⟨rb, lb, wb, mb⟩ ⟨i,j⟩
  have ha := ordinaryCoefficient ψ A.symm A.nondeg A.dY μ π A.D A.e a (A.x a)
    U χ A.zero A.one A.germ A.reg A.lower ra la wa ma i
  have hb := ordinaryCoefficient ψ B.symm B.nondeg B.dY ν σ B.D B.e b (B.x b)
    N ξ B.zero B.one B.germ B.reg B.lower rb lb wb mb j
  change A.D.coeff i a * B.D.coeff j b = indicator (Nontrivial (functionals (U.prod N)
    (prodCharacter χ ξ) (MixedProductTensor.external (π.rep i) (σ.rep j))))
  rw [ha, hb, (productStrong.{g,h,v,w,0,0,0,0} U N χ ξ).1]
  suffices ∀ P Q : Prop, indicator P * indicator Q = indicator (P ∧ Q) from this _ _
  intro P Q
  by_cases hP : P
  · rw [and_iff_right hP]
    simp [indicator, hP]
  · simp [indicator, hP]

end Langlands.Endoscopy.Generic
