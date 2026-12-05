import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductRealTwist
import Langlands.Covering.KazhdanPatterson.OppositeCoverParabolic
import Langlands.Representation.Jacquet.CanonicalLiftDefinitions

/-! # Inputs comparing induction from a parabolic and from its opposite

Three statements about the normalized inductions of a genuine representation of a covered Levi
along the standard parabolic of a block shape and along its opposite: generic nonzero
intertwiners in an unramified family, their specialization to fixed vectors, and equal
dimensions of fixed vectors. -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

/-- Generic nonzero intertwiners from the opposite induction, for a cover of `GL_r` by the
`n`-th roots of unity given by any central cocycle with a local splitting topology. Let `τ` be
an irreducible genuine representation of the covered Levi of a block shape `B` and let
`a₁, …, a_k` be pairwise distinct integers. For `s ∈ ℝ` let `τ_s` be the twist of `τ` by the
character `x ↦ ∏ᵢ |det xᵢ|^(s aᵢ)`, where `xᵢ` are the diagonal blocks of the image of `x`.
For all but finitely many `s` there is an intertwiner from the normalized induction of `τ_s`
along the parabolic opposite to the standard parabolic of `B` to its normalized induction
along the standard parabolic that is nonzero on some vector. -/
def KPOppositeGenericIntertwinerStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (B : BlockShape r)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B) (a : Fin B.length → ℤ),
    letI := D.topology
    τ.obj.IsIrreducible → Function.Injective a →
    {s : ℝ |
      let τs := (coveredLeviBlockRealPowerTwist B σ D ε (fun i => s * (a i : ℝ))).obj τ
      let X := ((kpOppositeNormalizedInduction σ D hn ε B).obj τs).obj
      let Y := ((kpNormalizedInduction σ D hn ε B).obj τs).obj
      ¬ ∃ (f : X.representation.IntertwiningMap Y.representation) (v : X), f v ≠ 0}.Finite

/-- Specialization of intertwiners on fixed vectors in the family of the previous statement,
for the same covers. Let `τ` be an admissible genuine representation of the covered Levi of a
block shape `B`, let `a₁, …, a_k` be integers, let `τ_s` be the twist of `τ` by
`x ↦ ∏ᵢ |det xᵢ|^(s aᵢ)`, and let `X_s` and `Y_s` be the normalized inductions of `τ_s` along
the opposite parabolic and the standard parabolic of `B`. Fix a compact open subgroup `K` of
the cover. Suppose that for infinitely many `s` some intertwiner `X_s → Y_s` is nonzero on a
`K`-fixed vector. Then for every `s` there is a nonzero linear map from the `K`-fixed vectors
of `X_s` to those of `Y_s` that commutes, for every `g` in the cover, with the operators
`v ↦ e_K(g v)` (`Jacquet.compressedAction`), where `e_K` is averaging over `K`. -/
def KPOppositeHeckeSpecializationStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (B : BlockShape r)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B) (a : Fin B.length → ℤ),
    letI := D.topology
    letI := D.isTopologicalGroup
    ∀ (K : OpenSubgroup σ.Extension) (hK : IsCompact (K : Set σ.Extension)),
    τ.obj.IsAdmissible →
    {s : ℝ |
      let τs := (coveredLeviBlockRealPowerTwist B σ D ε (fun i => s * (a i : ℝ))).obj τ
      let X := ((kpOppositeNormalizedInduction σ D hn ε B).obj τs).obj
      let Y := ((kpNormalizedInduction σ D hn ε B).obj τs).obj
      ∃ (f : X.representation.IntertwiningMap Y.representation)
        (v : fixedVectors X.representation K.toSubgroup), f v ≠ 0}.Infinite →
    ∀ s : ℝ,
      let τs := (coveredLeviBlockRealPowerTwist B σ D ε (fun i => s * (a i : ℝ))).obj τ
      let X := ((kpOppositeNormalizedInduction σ D hn ε B).obj τs).obj
      let Y := ((kpNormalizedInduction σ D hn ε B).obj τs).obj
      ∃ T : fixedVectors X.representation K.toSubgroup →ₗ[ℂ]
          fixedVectors Y.representation K.toSubgroup,
        T ≠ 0 ∧ ∀ g : σ.Extension,
          T ∘ₗ Jacquet.compressedAction X.representation X.isSmooth K hK g =
            Jacquet.compressedAction Y.representation Y.isSmooth K hK g ∘ₗ T

/-- Equal dimensions of fixed vectors for the two inductions, for the same covers. Let `τ` be an
admissible genuine representation of the covered Levi of a block shape `B`. Every neighbourhood
of the identity of the cover contains a compact open subgroup `K` for which the `K`-fixed
vectors of the normalized induction of `τ` along the opposite parabolic of `B` and those of its
normalized induction along the standard parabolic are finite-dimensional of the same
dimension. -/
def KPOppositeFixedDimensionStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (B : BlockShape r)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B),
    letI := D.topology
    τ.obj.IsAdmissible →
    let X := ((kpOppositeNormalizedInduction σ D hn ε B).obj τ).obj
    let Y := ((kpNormalizedInduction σ D hn ε B).obj τ).obj
    ∀ N ∈ nhds (1 : σ.Extension), ∃ K : OpenSubgroup σ.Extension,
      IsCompact (K : Set σ.Extension) ∧ (K : Set σ.Extension) ⊆ N ∧
        FiniteDimensional ℂ (fixedVectors X.representation K.toSubgroup) ∧
        FiniteDimensional ℂ (fixedVectors Y.representation K.toSubgroup) ∧
        Module.finrank ℂ (fixedVectors X.representation K.toSubgroup) =
          Module.finrank ℂ (fixedVectors Y.representation K.toSubgroup)

end Langlands.KazhdanPatterson
