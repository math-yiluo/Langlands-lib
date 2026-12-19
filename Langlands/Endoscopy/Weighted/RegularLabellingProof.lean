import Langlands.Endoscopy.Weighted.RegularLabelling
import Langlands.Endoscopy.Weighted.TameOperatorProof
import Langlands.Endoscopy.Weighted.TameDescentProof
import Langlands.Endoscopy.Weighted.TameEquivarianceProof
import Langlands.Endoscopy.Weighted.ToralAlgorithmProof
import Langlands.Endoscopy.Weighted.ToralLiftProof
import Langlands.Endoscopy.Weighted.StableParameterProof

/-!
# Regular labelling: proof

`regularLabelling` proves `RegularLabellingStatement` by applying the reduction
`regularLabelling_of_lift` to proofs of its six inputs: `tameOperatorStatement`,
`tameDescent`, `tameEquivariance`, `toralAlgorithm`, `toralLift`, and
`stableParameter` specialized to the frame `B` and the data `π`, `π₀`, `ρ`, `S`.
-/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open Nonstandard

universe u v w s t g

/-- Unique surjective stable labelling of the rational regular parameters
(Waldspurger, *Endoscopie et changement de caractéristique. Intégrales orbitales
pondérées*, §7.1). -/
theorem regularLabelling {D : BasedDatum.{u,v,w}} {F : Type s} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {k : Type t} [Field k] [Finite k] {A : FieldFrame k F} {B : TameFrame A}
    (P : TameGrading B) {Γ : Type g} [Group Γ] [Finite Γ] (π : UnramifiedQuotient F Γ)
    (π₀ : Gal(AlgebraicClosure k/k) →* Γ) (ρ : Γ →* D.datum.Aut) (S : Set D.I) :
    RegularLabellingStatement P π π₀ ρ S :=
  regularLabelling_of_lift P tameOperatorStatement tameDescent tameEquivariance
    toralAlgorithm toralLift (stableParameter B π π₀ ρ S)

end Langlands.Endoscopy.Weighted
