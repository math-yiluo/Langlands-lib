import Langlands.Endoscopy.GenericIntertwining.FullOrthogonalTemperedProductStatement
import Langlands.Endoscopy.GenericIntertwining.ArthurCorrectionProductInputs
import Langlands.Endoscopy.GenericIntertwining.EvenLeviScalarProof
import Langlands.Endoscopy.GenericIntertwining.EvenExtendedDefectProof
import Langlands.Endoscopy.GenericIntertwining.FullOrthogonalArthurDefectProductProof

/-! # Proof of `FullOrthogonalTemperedProductStatement`

For a flag without a wing, the central identity is needed only at the Tits defect.
In the split residual plane case the defect has zero last coordinate, so the
full block clause of `EvenLeviScalarStatement` still applies.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open EvenOrthogonal (Cuts StandardFlag)
open ClassicalTits Correspondence
open ClassicalTits.Even (fullPoints fullParabolic FullParabolicStatement fullFrame fullLevel
  stableFlag)
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints
  Langlands.Endoscopy.ClassicalTits.Even.PadicFull

universe u v w y uP uA vL wL i g r o a z

/-- `EvenLeviScalarStatement` (its second conjunct), `EvenExtendedDefectStatement` and
`FullOrthogonalArthurDefectProductStatement` imply `FullOrthogonalTemperedProductStatement`. -/
theorem fullOrthogonalTemperedProduct_of_inputs
    (scalar : EvenLeviScalarStatement.{u,uP,uA,vL,wL,i,g,r,o,a,y,z,w,v})
    (ext : EvenExtendedDefectStatement)
    (corr : FullOrthogonalArthurDefectProductStatement.{u,v,w,y}) :
    FullOrthogonalTemperedProductStatement.{u,v,w,y,uP,uA,vL,wL,i,g,r,o,a,z} := by
  intro hf p _ F ψ C ψF μF N m d f₁ f₂ f₃ L _ _ _ ρ hρ wt pair cont K
  let _ := PadicClassical.baseAlgebra F F.Carrier
  let _ : Algebra (baseExtension F).field L :=
    ((algebraMap F.Carrier L).comp (algebraMap (baseExtension F).field F.Carrier)).toAlgebra
  intro hform w w' hrel P x c A R hW hFold hfull h r s t q hread V _ _ π Jπ Jπ' s₀
    hK hKo hr hIw hadm hirr cGL hcGL Λ η ψL e X W _ _ τ Uσ _ _ σ hT
    hM₁ hR₁ hM₂ hR₂ Rπ Rπ' hmult ζ hζ J hJ hS B
  obtain ⟨J₀, hsp₀, hpair₀, hcent₀⟩ := (scalar F ρ hρ cGL hcGL X).2.1 hf f₁ Λ η ψL e _ τ σ hT h P
    hW.first J.pair hJ J.cont ψ C ζ hζ J.splitting hS
  have hlast : f₁.wing = none ∧ f₁.cuts.last = m ∧ IsSquare d.val → x.val (Fin.last m) = 0 := by
    intro hex
    obtain ⟨hr₁, hr₂⟩ := hfull hex
    have hext : (fullLevel f₁ ρ).extended = true := by simp [fullLevel, hex.1]
    rw [hW.defect_eq]
    exact (ext hr₁ hr₂ hext).2 (Fin.last m) rfl
  have hcent : ∀ v : V, π (Frame.eval h x (-1)) v = ((J₀.torus x.val).toMul : ℂ) • v := by
    intro v
    rw [← hcent₀ x hlast v]
    exact (unramifiedTwist_eval_neg_one h _ _ _ _ x v).symm
  have hB : J.factors R C.e C.ε C.system C.μ C.Φ = J₀.factors R C.e C.ε C.system C.μ C.Φ := by
    cases J
    cases J₀
    cases hpair₀
    cases hsp₀
    rfl
  have key := corr hf F ψ C μF N m d f₁ f₂ f₃ L ρ hρ wt pair cont K hform w w' hrel P x c A R hW
    hFold J₀ h q hread π Jπ Jπ' s₀ hK hKo hr hIw hadm hirr hcent hM₁ hR₁ hM₂ hR₂ hmult
  simp only [B, hB]
  exact key

/-- AGIKMS, Proposition 1.7.2 for the full even orthogonal group at a tempered
Levi parameter without a wing, assuming multiplicativity of the normalized same-Levi family. -/
theorem fullOrthogonalTemperedProduct :
    FullOrthogonalTemperedProductStatement.{u,v,w,y,uP,uA,vL,wL,i,g,r,o,a,z} :=
  fullOrthogonalTemperedProduct_of_inputs evenLeviScalar evenExtendedDefect
    fullOrthogonalArthurDefectProduct

end Langlands.Endoscopy.GenericIntertwining
