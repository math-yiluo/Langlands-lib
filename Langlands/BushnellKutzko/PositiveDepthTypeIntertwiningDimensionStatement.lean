import Langlands.BushnellKutzko.GLSimpleTypes
import Langlands.BushnellKutzko.RepresentationIntertwining

/-! # Intertwining spaces of a simple type of kind (a) at elements of `B_β^×` have dimension at
most one -/

open ValuativeRel

namespace Langlands.BushnellKutzko

universe uF uρ

/-- **BK93 (5.6.15), with (5.3.2)(ii), (5.5.4) and (5.5.5).** Let `(J, ρ)` be a simple type in
`GL_n(F)` exhibited by data of kind (a) (`IsSimpleTypeData ψF S q e`, transported along
`toLin`). For every `y ∈ GL_n(F)` whose image in `Aut_F(F^n)` lies in
`B_β^× = centralizerUnitGroup S.b`, the intertwining space `I_y(ρ)` has dimension at most one. -/
def PositiveDepthTypeIntertwiningDimensionStatement : Prop :=
  ∀ (F : Type uF) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ), 0 < n → ∀ (ψF : AddChar F ℂ)
    (J : Subgroup (GeneralLinear n F)) (ρ : SmoothRep.{0, uF, uρ} ℂ J)
    (S : Stratum 𝒪[F] F (Fin n → F)) (q : S.DefiningSequenceChoice) (e : ℕ),
    IsSimpleTypeData (W := (ρ : Type uρ)) ψF S q e (glRepresentationToAut ρ) →
    ∀ y : GeneralLinear n F, Matrix.GeneralLinearGroup.toLin y ∈ centralizerUnitGroup S.b →
      Module.finrank ℂ (intertwiningSpace ρ.representation ρ.representation y) ≤ 1

end Langlands.BushnellKutzko
