import Langlands.Endoscopy.GenericIntertwining.UnitaryTemperedProductStatement
import Langlands.Endoscopy.GenericIntertwining.UnitaryArthurCorrectionProductProof
import Langlands.Endoscopy.GenericIntertwining.UnitaryBlockParameterProof
import Langlands.Endoscopy.GenericIntertwining.ArthurCorrectionProductInputs

/-! # Products of Arthur's normalized Weyl operators on quasi-split unitary groups at tempered parameters

`unitaryTemperedProduct` proves `UnitaryTemperedProductStatement`, the case of
Proposition 1.7.2 of AGIKMS v3 (arXiv:2410.13504v3) for the quasi-split unitary groups
`QuasiSplitUnitary.points F E₀ b n` at an unramified twist `π_{s₀}` with a tempered Levi
parameter, given the multiplicativity of Arthur's normalized same-Levi operators.

The proof combines two results. `unitaryBlockParameter` realizes the unitary block pairs of the
Levi parameter of `π_{s₀}` by a parameter datum whose torus gives the central character of
`π_{s₀}` at the elements `y(-1)` of the split centre. The twist is trivial on these elements,
so the same datum supplies the central character hypothesis for `π` in
`unitaryArthurCorrectionProduct`. The reduction `unitaryTemperedProduct_of_inputs` then
identifies the scalar factors using the common pairs and splitting.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open EvenOrthogonal (Cuts StandardFlag)
open ClassicalTits Correspondence
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.SplitBC.PadicPoints Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

attribute [local instance] QuasiSplitUnitary.intermediateAlgebra

universe u v w y uP uA vL wL i g r o a z

/-- `UnitaryBlockParameterStatement` and `UnitaryArthurCorrectionProductStatement` imply
`UnitaryTemperedProductStatement`. -/
theorem unitaryTemperedProduct_of_inputs
    (scalar : UnitaryBlockParameterStatement.{u,w,uP,uA,vL,wL,i,g,r,o,a,y,z,v})
    (corr : UnitaryArthurCorrectionProductStatement.{u,v,w,y}) :
    UnitaryTemperedProductStatement.{u,v,w,y,uP,uA,vL,wL,i,g,r,o,a,z} := by
  intro p _ F E₀ _ _ _ ψ C ψF μF N b n c₁ c₂ c₃ wt pair cont K
  let _ := PadicClassical.baseAlgebra F F.Carrier
  let _ : Algebra (baseExtension F).field E₀.Carrier :=
    ((algebraMap F.Carrier E₀.Carrier).comp (algebraMap (baseExtension F).field F.Carrier)).toAlgebra
  intro hform w w' hvalid hrel P x c A R hW hFold h r s t q hread V _ _ _ π Jπ Jπ' s₀
    hK hKo hr hIw hadm hirr D κ cGL hcGL qD Λ ψL e X W _ _ τ Uσ _ _ σ hT
    hM₁ hR₁ hM₂ hR₂ Rπ Rπ' hmult hD σW hσW J hJ hS B
  obtain ⟨J₀, hsp₀, hpair₀, hcent₀⟩ := scalar F E₀ D κ b c₁ cGL hcGL qD Λ ψL e X _ τ σ hT h P
    hW.first hD σW hσW J.pair hJ J.cont ψ C J.splitting hS
  have hcent : ∀ (y : (Unitary.level b c₁).splitCenter) (v : V),
      π (Frame.eval h y (-1)) v = ((J₀.torus y.val).toMul : ℂ) • v := by
    intro y v
    rw [← hcent₀ y v]
    exact (unramifiedTwist_eval_neg_one h _ _ _ _ y v).symm
  have hB : J.factors R C.e C.ε C.system C.μ C.Φ = J₀.factors R C.e C.ε C.system C.μ C.Φ := by
    cases J
    cases J₀
    cases hpair₀
    cases hsp₀
    rfl
  have key := corr F E₀ ψ C μF N b n c₁ c₂ c₃ wt pair cont K hform w w' hvalid hrel P x c A R hW
    hFold J₀ h q hread π Jπ Jπ' s₀ hK hKo hr hIw hadm hirr hcent hM₁ hR₁ hM₂ hR₂ hmult
  simp only [B, hB]
  exact key

/-- Proposition 1.7.2 of AGIKMS v3 on quasi-split unitary groups at an unramified twist `π_{s₀}`
with a tempered Levi parameter, for Arthur's normalized same-Levi operators at `s₀` assumed
multiplicative on `P(M)`, with the scalars of the unitary block pairs of the Levi parameter. -/
theorem unitaryTemperedProduct :
    UnitaryTemperedProductStatement.{u,v,w,y,uP,uA,vL,wL,i,g,r,o,a,z} :=
  unitaryTemperedProduct_of_inputs unitaryBlockParameter unitaryArthurCorrectionProduct

end Langlands.Endoscopy.GenericIntertwining
