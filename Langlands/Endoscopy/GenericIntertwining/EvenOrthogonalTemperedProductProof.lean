import Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalTemperedProductStatement
import Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalArthurCorrectionProductProof
import Langlands.Endoscopy.GenericIntertwining.EvenLeviScalarProof
import Langlands.Endoscopy.GenericIntertwining.ArthurCorrectionProductInputs

/-! # Tempered product for quasi-split `SO_{2m+2}` and flags without wing

The Levi scalar theorem provides the central character required by
`evenOrthogonalArthurCorrectionProduct`. Only the pairs and splitting of the
parameter enter the factors in the product formula.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits Correspondence
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u v w y uP uA vL wL i g r o a z

/-- AGIKMS Proposition 1.7.2 for quasi-split `SO_{2m+2}` at tempered Levi
parameters, for flags without wing and assuming same-Levi multiplicativity. -/
theorem evenOrthogonalTemperedProduct :
    EvenOrthogonalTemperedProductStatement.{u,v,w,y,uP,uA,vL,wL,i,g,r,o,a,z} := by
  intro p _ F ψ C ψF μF N m d f₁ f₂ f₃ L _ _ _ ρ hρ wt pair cont K
  let _ := PadicClassical.baseAlgebra F F.Carrier
  let _ : Algebra (baseExtension F).field L :=
    ((algebraMap F.Carrier L).comp (algebraMap (baseExtension F).field F.Carrier)).toAlgebra
  intro hform w w' hrel P x c A R hW hFold h r s t q hread V _ _ π Jπ Jπ' s₀
    hK hKo hr hIw hadm hirr cGL hcGL Λ η ψL e X W _ _ τ Uσ _ _ σ hT
    hM₁ hR₁ hM₂ hR₂ Rπ Rπ' hmult ζ hζ J hJ hS B
  obtain ⟨J₀, hsp₀, hpair₀, hcent₀⟩ :=
    (evenLeviScalar.{u,uP,uA,vL,wL,i,g,r,o,a,y,z,w,v} F ρ hρ cGL hcGL X).1
      f₁ Λ η ψL e _ τ σ hT h P hW.first J.pair hJ J.cont ψ C ζ hζ J.splitting hS
  have hcent : ∀ (y : (Even.level f₁ ρ).splitCenter) (v : V),
      π (Frame.eval h y (-1)) v = ((J₀.torus y.val).toMul : ℂ) • v := by
    intro y v
    rw [← hcent₀ y False.elim v, unramifiedTwist_eval_neg_one]
  have hB : J.factors R C.e C.ε C.system C.μ C.Φ = J₀.factors R C.e C.ε C.system C.μ C.Φ := by
    cases J
    cases J₀
    cases hpair₀
    cases hsp₀
    rfl
  simp only [B, hB]
  exact evenOrthogonalArthurCorrectionProduct.{u,v,w,y} F ψ C μF N m d f₁ f₂ f₃ L ρ hρ
    wt pair cont K hform w w' hrel P x c A R hW hFold J₀ h q hread π Jπ Jπ' s₀ hK hKo hr hIw
    hadm hirr hcent hM₁ hR₁ hM₂ hR₂ hmult

end Langlands.Endoscopy.GenericIntertwining
