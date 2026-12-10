import Langlands.Algebra.HarishChandra.BorelIndependence
import Langlands.Algebra.LieCentralRadicalBaseChange
import Langlands.Representation.RealReductive.Cartan
import Langlands.Representation.RealReductive.HarishChandraModule
import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthStatement
import Langlands.Representation.RealReductive.LeviGroup

/-! # The infinitesimal character of normalized induction -/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

namespace Langlands.RealReductive

open Langlands.Algebra.HarishChandra
open Langlands.Algebra.LieCentralRadical (baseChangeHom)

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

section ComplexCartan

variable {L : Type u} [LieRing L] [LieAlgebra ℂ L]

/-- The parameter `Λ` gives the central character `χ` by the Harish-Chandra
shift. In the mirror Verma right ideal, with positive roots determined by
`X`, the corresponding weight is `Λ + ρ_X`. -/
def IsHarishChandraParameter (H : LieSubalgebra ℂ L) (Λ : H →ₗ[ℂ] ℂ)
    (χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) →ₐ[ℂ] ℂ) : Prop :=
  ∃ (B : WeightBasis H) (X : H), IsRealRegular H X ∧
    ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L),
      (z : UniversalEnvelopingAlgebra ℂ L) -
        algebraMap ℂ (UniversalEnvelopingAlgebra ℂ L) (χ z) ∈
      vermaIdeal H X (Λ + B.rho X)

/-- The Weyl group on the dual of an absolute complex Cartan. For opposite root
vectors `e, f`, the bracket `h = [e, f]` normalized by `α(h) = 2` gives the
reflection `Λ ↦ Λ - Λ(h) α`. -/
def absoluteWeylGroup (H : LieSubalgebra ℂ L) : Subgroup ((H →ₗ[ℂ] ℂ) ≃ₗ[ℂ] (H →ₗ[ℂ] ℂ)) :=
  Subgroup.closure {s | ∃ (α : H →ₗ[ℂ] ℂ) (h : H) (e f : L),
    e ∈ LieModule.weightSpace L (⇑α) ∧ f ∈ LieModule.weightSpace L (-⇑α) ∧
      ⁅e, f⁆ = (h : L) ∧ α h = 2 ∧ ∀ Λ, s Λ = Λ - Λ h • α}

end ComplexCartan

section RealGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The center of the complex enveloping algebra acts on the Harish-Chandra
module of `π` by the specified algebra character. -/
def HasInfinitesimalCharacterOnHarishChandraModule (R : RealReductiveGroup 𝔸 G)
    (π : FrechetRepresentation.{v, w} G) (χ : R.envelopingCenter →ₐ[ℂ] ℂ) : Prop :=
  ∃ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π))
    (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π)),
    IsHarishChandraModuleOf R π ρ dπ ∧ HasSpecifiedInfinitesimalCharacter R dπ χ

end RealGroup

/-- The complexification of a real Lie subalgebra inside the complexification of
its ambient Lie algebra. -/
private abbrev complexifiedSubalgebra {L : Type u} [LieRing L] [LieAlgebra ℝ L]
    (H : LieSubalgebra ℝ L) : LieSubalgebra ℂ (ℂ ⊗[ℝ] L) :=
  (baseChangeHom (K := ℂ) H.incl).range

/-- For a linear real reductive group of inner type, normalized induction
adds `ν` to the infinitesimal character parameter of the inducing representation.
The parameters for a fixed character form an absolute Weyl orbit, so at most
one exponent can occur per Weyl element for a fixed inducing parameter.
Knapp 1986, Proposition 8.22 and (8.34)–(8.36), printed p. 225, with
Proposition 8.20 and (8.33), printed p. 224. -/
def InducedInfinitesimalCharacterStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R), R.IsInnerType →
    ∀ (T : LieSubalgebra ℝ P.zeroLevi.lieAlgebra), P.zeroLevi.IsThetaStableCartan T →
      ∃ (H : LieSubalgebra ℝ R.lieAlgebra) (e : (P.splitPart × T) ≃ₗ[ℝ] H),
        R.IsCartanSubalgebra H ∧
        (∀ (a : P.splitPart) (t : T), ((e (a, t) : R.lieAlgebra) : 𝔸) =
          (a : 𝔸) + ((t : P.zeroLevi.lieAlgebra) : 𝔸)) ∧
        let TC := complexifiedSubalgebra T
        let HC := complexifiedSubalgebra H
        IsSplitCartan TC ∧ IsSplitCartan HC ∧ Finite (absoluteWeylGroup HC) ∧
        (∀ Λ : HC →ₗ[ℂ] ℂ, ∃! χ, IsHarishChandraParameter HC Λ χ) ∧
        (∀ Λ Λ' : HC →ₗ[ℂ] ℂ,
          (∃ χ, IsHarishChandraParameter HC Λ χ ∧ IsHarishChandraParameter HC Λ' χ) ↔
            ∃ s : absoluteWeylGroup HC, s.1 Λ = Λ') ∧
        ∀ (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (Λσ : TC →ₗ[ℂ] ℂ)
          (χσ : P.zeroLevi.envelopingCenter →ₐ[ℂ] ℂ),
          IsHarishChandraParameter TC Λσ χσ →
          HasInfinitesimalCharacterOnHarishChandraModule P.zeroLevi σ.toFrechet χσ →
          let agrees (Λ : HC →ₗ[ℂ] ℂ) (ν : P.ComplexDual) :=
            ∀ (a : P.splitPart) (t : T),
              Λ ((baseChangeHom (K := ℂ) H.incl).rangeRestrict (1 ⊗ₜ[ℝ] e (a, t))) =
                Λσ ((baseChangeHom (K := ℂ) T.incl).rangeRestrict (1 ⊗ₜ[ℝ] t)) + ν a
          (∀ ν : P.ComplexDual, ∃ (Λ : HC →ₗ[ℂ] ℂ) (χ : R.envelopingCenter →ₐ[ℂ] ℂ),
            agrees Λ ν ∧ IsHarishChandraParameter HC Λ χ ∧
              HasInfinitesimalCharacterOnHarishChandraModule R
                (P.normalizedInduction σ ν).toFrechet χ) ∧
          ∀ Λ : HC →ₗ[ℂ] ℂ,
            let fiber : Set P.ComplexDual :=
              {ν | ∃ s : absoluteWeylGroup HC, agrees (s.1 Λ) ν}
            (∀ s : absoluteWeylGroup HC, {ν | agrees (s.1 Λ) ν}.Subsingleton) ∧
              fiber.Finite ∧ Nat.card fiber ≤ Nat.card (absoluteWeylGroup HC)

end Langlands.RealReductive
