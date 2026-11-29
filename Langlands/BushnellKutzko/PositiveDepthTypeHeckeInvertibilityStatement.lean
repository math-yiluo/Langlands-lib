import Langlands.BushnellKutzko.GLSimpleTypes
import Langlands.BushnellKutzko.RepresentationIntertwining
import Langlands.Representation.Hecke.CosetKernel

/-! # Invertibility of the Hecke kernels of a simple type of kind (a) on one double coset -/

open ValuativeRel

noncomputable section

namespace Langlands.BushnellKutzko

open Langlands.Hecke.CosetKernel

universe uF uρ

/-- **BK93 (5.6.6), with (5.4.6)(ii), (5.4.8)–(5.4.9), (5.5.11) and (5.5.17): the Hecke
kernels of a simple type of kind (a) supported on one double coset `J x⁻¹ J`, `x ∈ B_β^×`, are
invertible.** Let `(J, ρ)` be a simple type in `GL_n(F)` exhibited by data of kind (a)
(`IsSimpleTypeData ψF S q e`, transported along `toLin`). For every `x ∈ GL_n(F)` whose image in
`Aut_F(F^n)` lies in `B_β^× = centralizerUnitGroup S.b` and every nonzero intertwiner
`Θ ∈ I_x(ρ)`, the kernel `cosetKernel ρ x Θ`, supported on `J x⁻¹ J` with value `Θ` at `x⁻¹`,
has a two-sided inverse for coset convolution among the coset-finite Hecke kernels of `ρ`. -/
def PositiveDepthTypeHeckeInvertibilityStatement : Prop :=
  ∀ (F : Type uF) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ), 0 < n → ∀ (ψF : AddChar F ℂ)
    (J : Subgroup (GeneralLinear n F)) (ρ : SmoothRep.{0, uF, uρ} ℂ J)
    (S : Stratum 𝒪[F] F (Fin n → F)) (q : S.DefiningSequenceChoice) (e : ℕ),
    IsSimpleTypeData (W := (ρ : Type uρ)) ψF S q e (glRepresentationToAut ρ) →
    ∀ x : GeneralLinear n F, Matrix.GeneralLinearGroup.toLin x ∈ centralizerUnitGroup S.b →
    ∀ Θ : intertwiningSpace ρ.representation ρ.representation x, Θ ≠ 0 →
    ∃ p : GeneralLinear n F → ((ρ : Type uρ) →ₗ[ℂ] (ρ : Type uρ)),
      IsHeckeKernel ρ.representation p ∧ IsCosetFinite J p ∧
      conv J (cosetKernel ρ.representation x Θ.toLinearMap) p = unit ρ.representation ∧
      conv J p (cosetKernel ρ.representation x Θ.toLinearMap) = unit ρ.representation

end Langlands.BushnellKutzko
