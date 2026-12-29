import Langlands.Endoscopy.GenericIntertwining.FullOrthogonalWingTemperedProductStatement
import Langlands.Endoscopy.GenericIntertwining.FullOrthogonalArthurCorrectionProductProof
import Langlands.Endoscopy.GenericIntertwining.ArthurCorrectionProductInputs
import Langlands.Endoscopy.GenericIntertwining.EvenLeviScalarProof

/-! # Proof of `FullOrthogonalWingTemperedProductStatement`

Proposition 1.7.2 of AGIKMS v3 on split `O_{2m+2}` for a standard flag with a wing, at an
unramified twist `π_{s₀}` with a tempered Levi parameter. The fourth conjunct of
`EvenLeviScalarStatement` (wing flags of split `O_{2m+2}`) realizes the block pairs of the Levi
parameter by a parameter datum with the central scalars of `π_{s₀}` at minus one, and
`FullOrthogonalArthurCorrectionProductStatement` is the proposition with these central scalars as
a hypothesis. `fullOrthogonalWingTemperedProduct_of_inputs` derives the target from these two
statements.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open EvenOrthogonal (Cuts StandardFlag)
open ClassicalTits Correspondence
open ClassicalTits.Even (fullPoints fullParabolic FullParabolicStatement fullFrame fullLevel)
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints
  Langlands.Endoscopy.ClassicalTits.Even.PadicFull

universe u v w y uP uA z

/-- `EvenLeviScalarStatement` (its fourth conjunct) and
`FullOrthogonalArthurCorrectionProductStatement` imply
`FullOrthogonalWingTemperedProductStatement`. -/
theorem fullOrthogonalWingTemperedProduct_of_inputs
    (scalar : EvenLeviScalarStatement.{u,uP,uA,0,0,0,0,0,0,0,y,z,w,v})
    (corr : FullOrthogonalArthurCorrectionProductStatement.{u,v,w,y}) :
    FullOrthogonalWingTemperedProductStatement.{u,v,w,y,uP,uA,z} := by
  intro hf p _ F ψ C ψF μF N m d c₀ a f₂ f₃ L _ _ _ ρ hρ wt pair cont K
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
  obtain ⟨J₀, hsp₀, hpair₀, hcent₀⟩ := (scalar F ρ hρ cGL hcGL X).2.2.2 hf c₀ a _ τ hT h P
    hW.first J.pair hJ J.cont ψ C ζ hζ J.splitting hdisc
  have hcent : ∀ (y : (fullLevel (⟨c₀, some a⟩ : StandardFlag m d) ρ).splitCenter) (v : V),
      π (Frame.eval h y (-1)) v = ((J₀.torus y.val).toMul : ℂ) • v := by
    intro y v
    rw [← hcent₀ y False.elim v]
    exact (unramifiedTwist_eval_neg_one h _ _ _ _ y v).symm
  have hB : J.factors R C.e C.ε C.system C.μ C.Φ = J₀.factors R C.e C.ε C.system C.μ C.Φ := by
    cases J
    cases J₀
    cases hpair₀
    cases hsp₀
    rfl
  have key := corr hf F ψ C μF N m d ⟨c₀, some a⟩ f₂ f₃ L ρ hρ wt pair cont K hform w w' hrel P x c
    A R hW hFold J₀ h q hread π Jπ Jπ' s₀ hK hKo hr hIw hadm hirr hcent hM₁ hR₁ hM₂ hR₂ hmult
  simp only [B, hB]
  exact key

/-- AGIKMS, Proposition 1.7.2 for a wing flag of split `O_{2m+2}` at a tempered Levi parameter. -/
theorem fullOrthogonalWingTemperedProduct :
    FullOrthogonalWingTemperedProductStatement.{u,v,w,y,uP,uA,z} :=
  fullOrthogonalWingTemperedProduct_of_inputs evenLeviScalar fullOrthogonalArthurCorrectionProduct

end Langlands.Endoscopy.GenericIntertwining
