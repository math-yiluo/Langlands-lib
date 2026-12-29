import Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalWingTemperedProductStatement
import Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalArthurCorrectionProductStatement
import Langlands.Endoscopy.GenericIntertwining.ArthurCorrectionProductInputs

/-! # Reduction of `EvenOrthogonalWingTemperedProductStatement` to its two inputs

`EvenLeviScalarStatement` (its third conjunct, for wing flags of split `SO_{2m+2}`) and
`EvenOrthogonalArthurCorrectionProductStatement` together imply
`EvenOrthogonalWingTemperedProductStatement`.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open EvenOrthogonal (Cuts StandardFlag)
open ClassicalTits Correspondence
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u v w y uP uA z

/-- `EvenLeviScalarStatement` (its third conjunct) and
`EvenOrthogonalArthurCorrectionProductStatement` imply
`EvenOrthogonalWingTemperedProductStatement`. -/
theorem evenOrthogonalWingTemperedProduct_of_inputs
    (scalar : EvenLeviScalarStatement.{u,uP,uA,0,0,0,0,0,0,0,y,z,w,v})
    (corr : EvenOrthogonalArthurCorrectionProductStatement.{u,v,w,y}) :
    EvenOrthogonalWingTemperedProductStatement.{u,v,w,y,uP,uA,z} := by
  intro p _ F ψ C ψF μF N m d c₀ a f₂ f₃ L _ _ _ ρ hρ wt pair cont K
  let _ := PadicClassical.baseAlgebra F F.Carrier
  let _ : Algebra (baseExtension F).field L :=
    ((algebraMap F.Carrier L).comp (algebraMap (baseExtension F).field F.Carrier)).toAlgebra
  intro hform w w' hrel P x c A R hW hFold h r s t q hread V _ _ π Jπ Jπ' s₀
    hK hKo hr hIw hadm hirr cGL hcGL X W _ _ τ hT
    hM₁ hR₁ hM₂ hR₂ Rπ Rπ' hmult J hJ hS B
  let ζ : AlgebraicClosure F.Carrier := algebraMap F.Carrier (AlgebraicClosure F.Carrier) a.val
  have hζ : ζ ^ 2 = algebraMap F.Carrier (AlgebraicClosure F.Carrier) d.val := by
    simp only [ζ]
    rw [← map_pow, a.property]
  have hdisc : J.splitting.ForDiscriminant d ζ :=
    ⟨fun _ => hS, fun hns => absurd ⟨a.val, ((sq a.val).symm.trans a.property).symm⟩ hns⟩
  obtain ⟨J₀, hsp₀, hpair₀, hcent₀⟩ := (scalar F ρ hρ cGL hcGL X).2.2.1 c₀ a _ τ hT h P
    hW.first J.pair hJ J.cont ψ C ζ hζ J.splitting hdisc
  have hcent : ∀ (y : (Even.level (⟨c₀, some a⟩ : StandardFlag m d) ρ).splitCenter) (v : V),
      π (Frame.eval h y (-1)) v = ((J₀.torus y.val).toMul : ℂ) • v := by
    intro y v
    rw [← hcent₀ y False.elim v, unramifiedTwist_eval_neg_one]
  have hB : J.factors R C.e C.ε C.system C.μ C.Φ = J₀.factors R C.e C.ε C.system C.μ C.Φ := by
    cases J
    cases J₀
    cases hpair₀
    cases hsp₀
    rfl
  have key := corr F ψ C μF N m d ⟨c₀, some a⟩ f₂ f₃ L ρ hρ wt pair cont K hform w w' hrel P x c
    A R hW hFold J₀ h q hread π Jπ Jπ' s₀ hK hKo hr hIw hadm hirr hcent hM₁ hR₁ hM₂ hR₂ hmult
  simp only [B, hB]
  exact key

end Langlands.Endoscopy.GenericIntertwining
