import Langlands.Endoscopy.GenericIntertwining.SplitBCTemperedProductStatement
import Langlands.Endoscopy.GenericIntertwining.SplitBCBlockParameterProof
import Langlands.Endoscopy.GenericIntertwining.SplitBCArthurCorrectionProductProof
import Langlands.Endoscopy.GenericIntertwining.ArthurCorrectionProductInputs
import Langlands.Correspondence.HenniartUnramified.Extension

/-! # Proof of `SplitBCTemperedProductStatement`

Proposition 1.7.2 of AGIKMS v3 on `Sp_{2n}` and `SO_{2n+1}` at an unramified twist `π_{s₀}`
with a tempered Levi parameter. The theorem `splitBCTemperedProduct_of_inputs` derives
`SplitBCTemperedProductStatement` from `SplitBCBlockParameterStatement` (a parameter datum
realizing the block pairs of the Levi parameter, with the central scalars at `-1`) and
`SplitBCArthurCorrectionProductStatement` (the proposition with these central scalars as a
hypothesis).
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open EvenOrthogonal (Cuts)
open ClassicalTits
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints

universe u v y uP uA vL wL i g r o a z

/-- `SplitBCBlockParameterStatement` and `SplitBCArthurCorrectionProductStatement`
imply `SplitBCTemperedProductStatement`. -/
theorem splitBCTemperedProduct_of_inputs
    (scalar : SplitBCBlockParameterStatement.{u,uP,uA,vL,wL,i,g,r,o,a,y,z,v})
    (corr : SplitBCArthurCorrectionProductStatement.{u,v,y}) :
    SplitBCTemperedProductStatement.{u,v,y,uP,uA,vL,wL,i,g,r,o,a,z} := by
  intro p _ F ψ C ψF μF N b n c₁ c₂ c₃ wt pair cont K
  let _ := PadicClassical.baseAlgebra F F.Carrier
  intro hform w w' hrel P x c A R hW hFold h r s t q hread V _ _ _ π Jπ Jπ' s₀
    hK hKo hr hIw hadm hirr cGL hcGL Λ ψL e X W _ _ τ Uσ _ _ σ hT
    hM₁ hR₁ hM₂ hR₂ Rπ Rπ' hmult J hJ hsplit B
  have hirr' : (unramifiedTwist π (splitBCBlockValuation F b c₁)
      ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) s₀).IsIrreducible :=
    Langlands.FiniteRepresentation.SplitDegree.isIrreducible_twist _ π hirr
  obtain ⟨J₀, hsp₀, hpair₀, -, hcent₀⟩ := scalar F b c₁ cGL hcGL Λ ψL e X _ τ σ hT hirr' P
    hW.first J.pair hJ J.cont ψ C
  have hcent : ∀ (y : (BC.level b c₁).splitCenter) (v : V),
      π (Frame.eval h y (-1)) v = ((J₀.torus y.val).toMul : ℂ) • v := by
    intro y v
    rw [← hcent₀ h y v, unramifiedTwist_eval_neg_one]
  have hB : J.factors R C.e C.ε C.system C.μ C.Φ = J₀.factors R C.e C.ε C.system C.μ C.Φ := by
    have hs : J.splitting = J₀.splitting := hsplit.trans hsp₀.symm
    cases J
    cases J₀
    cases hpair₀
    cases hs
    rfl
  have key := corr F ψ C μF N b n c₁ c₂ c₃ wt pair cont K hform w w' hrel P x c A R hW hFold
    J₀ h q hread π Jπ Jπ' s₀ hK hKo hr hIw hadm hirr hcent hM₁ hR₁ hM₂ hR₂ hmult
  simp only [B, hB]
  exact key

/-- AGIKMS, Proposition 1.7.2 for split symplectic and odd special orthogonal groups
at a tempered Levi parameter, assuming multiplicativity of Arthur's operators. -/
theorem splitBCTemperedProduct :
    SplitBCTemperedProductStatement.{u,v,y,uP,uA,vL,wL,i,g,r,o,a,z} :=
  splitBCTemperedProduct_of_inputs splitBCBlockParameter splitBCArthurCorrectionProduct

end Langlands.Endoscopy.GenericIntertwining
