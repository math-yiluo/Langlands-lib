import Langlands.BushnellKutzko.GLSimpleTypes
import Langlands.BushnellKutzko.RepresentationIntertwining

/-! # Factorization of the intertwining double cosets of a simple type of kind (a) along
simple reflections -/

open ValuativeRel
open scoped Pointwise

namespace Langlands.BushnellKutzko

universe uF uρ

/-- **Consequence of BK93 (5.5.11), (5.6.11)–(5.6.13) and (1.6.1).** Let `(J, ρ)` be a simple
type in `GL_n(F)` exhibited by data of kind (a) (`IsSimpleTypeData ψF S q e`, transported along
`toLin`), and let `y ∈ GL_n(F)` have image in `B_β^× = centralizerUnitGroup S.b` and intertwine
`ρ`. Then there are `p` and a list `s₁, …, s_k` of elements with image in `B_β^×` such that
* `p` normalizes `J` and intertwines `ρ`;
* every `sᵢ` is an involution intertwining `ρ`, and every element of `J sᵢ J sᵢ J` that
  intertwines `ρ` lies in `J` or in `J sᵢ J`;
* `y ∈ J p s₁ ⋯ s_k J`;
* for `0 ≤ j < k`, every element of `J (p s₁ ⋯ s_j) J s_{j+1} J` that intertwines `ρ` lies in
  `J (p s₁ ⋯ s_{j+1}) J`. -/
def PositiveDepthTypeHeckeFactorizationStatement : Prop :=
  ∀ (F : Type uF) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ), 0 < n → ∀ (ψF : AddChar F ℂ)
    (J : Subgroup (GeneralLinear n F)) (ρ : SmoothRep.{0, uF, uρ} ℂ J)
    (S : Stratum 𝒪[F] F (Fin n → F)) (q : S.DefiningSequenceChoice) (e : ℕ),
    IsSimpleTypeData (W := (ρ : Type uρ)) ψF S q e (glRepresentationToAut ρ) →
    ∀ y : GeneralLinear n F, Matrix.GeneralLinearGroup.toLin y ∈ centralizerUnitGroup S.b →
      y ∈ representationSelfIntertwining ρ.representation →
      ∃ (p : GeneralLinear n F) (l : List (GeneralLinear n F)),
        Matrix.GeneralLinearGroup.toLin p ∈ centralizerUnitGroup S.b ∧
        J.map (MulAut.conj p).toMonoidHom = J ∧
        p ∈ representationSelfIntertwining ρ.representation ∧
        (∀ s ∈ l, Matrix.GeneralLinearGroup.toLin s ∈ centralizerUnitGroup S.b ∧
          s * s = 1 ∧
          s ∈ representationSelfIntertwining ρ.representation ∧
          ∀ g ∈ (J : Set (GeneralLinear n F)) * {s} * J * {s} * J,
            g ∈ representationSelfIntertwining ρ.representation →
              g ∈ J ∨ g ∈ (J : Set (GeneralLinear n F)) * {s} * J) ∧
        y ∈ (J : Set (GeneralLinear n F)) * {p * l.prod} * J ∧
        ∀ (j : ℕ) (hj : j < l.length),
          ∀ g ∈ (J : Set (GeneralLinear n F)) * {p * (l.take j).prod} * J * {l[j]} * J,
            g ∈ representationSelfIntertwining ρ.representation →
              g ∈ (J : Set (GeneralLinear n F)) * {p * (l.take (j + 1)).prod} * J

end Langlands.BushnellKutzko
