import Langlands.Analysis.CompactGroupAverage
import Langlands.Representation.RealReductive.LanglandsClassification.Data
import Langlands.Representation.RealReductive.InnerType

/-!
# The Langlands classification of linear real reductive groups

The kernel, conjugacy and exhaustion statements for Langlands quotients.
-/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Archimedean MeasureTheory
open scoped InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

private def oppositePair (P : ParabolicPair R) : ParabolicPair R :=
  { P with
    regular := -P.regular
    regular_mem := P.splitPart.neg_mem P.regular_mem
    regular_spec := fun Y hY h => P.regular_spec Y hY (by simpa using h) }

/-- Conjugacy of the parabolic subgroups, split subspaces, exponents, and inducing
representations by an element of the ambient maximal compact subgroup. -/
def IsKConjugateLanglandsData
    (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (P' : ParabolicPair R) (σ' : HilbertRepresentation.{v, w} P'.zeroLeviSubgroup)
    (ν' : P'.ComplexDual) : Prop :=
  ∃ k : R.maximalCompact,
    let conjugation := (MulAut.conj (k : G)).toMonoidHom
    P'.parabolicSubgroup = P.parabolicSubgroup.map conjugation ∧
    Submodule.map (R.ad (k : G)) P.splitPart = P'.splitPart ∧
    (∀ (H : P.splitPart) (H' : P'.splitPart), (H' : 𝔸) = R.ad (k : G) H →
      ν' H' = ν H) ∧
    P'.zeroLeviSubgroup = P.zeroLeviSubgroup.map conjugation ∧
    ∃ e : σ.Space ≃L[ℂ] σ'.Space,
      ∀ (m : P.zeroLeviSubgroup) (m' : P'.zeroLeviSubgroup), (m' : G) = conjugation m →
        ∀ x, e (σ.action m x) = σ'.action m' (e x)

/-- In the open chamber the largest proper submodule is the kernel of the integral
intertwiner to the opposite induced representation. The quotient is irreducible and
every irreducible quotient is equivalent to it. -/
def LanglandsQuotientUniqueStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsInnerType →
  ∀ (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual),
    IsLanglandsData P σ ν →
    let P' := oppositePair P
    let V := (P.normalizedInduction σ ν).toFrechet
    let V' := (P'.normalizedInduction σ ν).toFrechet
    ∃ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V))
      (dV : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V))
      (hV : IsHarishChandraModuleOf R V ρ dV)
      (ρ' : Representation ℂ R.maximalCompact (harishChandraSpace R V'))
      (dV' : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V'))
      (hV' : IsHarishChandraModuleOf R V' ρ' dV'),
    let X := GKModule.ofRepresentation V ρ dV hV
    let X' := GKModule.ofRepresentation V' ρ' dV' hV'
    ∃ j : X.Space →ₗ[ℂ] X'.Space, X.IsIntertwiner X' j ∧
      (let N := P.coverNbar (MonoidHom.id G)
       letI : MeasurableSpace N := borel N
       ∃ μ : Measure N, μ.IsHaarMeasure ∧
         ∀ x : X.Space,
           ∃ (F : P.normalizedInductionSmooth σ ν) (F' : P'.normalizedInductionSmooth σ ν),
             P.normalizedInductionEmbed σ ν F = x.val ∧
             P'.normalizedInductionEmbed σ ν F' = (j x).val ∧
             ∀ (g : G) (z : σ.Space),
               Langlands.Analysis.IsOrbitFinite (σ.action.comp P.zeroLevi.maximalCompact.subtype) z →
               Integrable (fun n : N => ⟪z, F.val (g * (n : G))⟫_ℂ) μ ∧
               ⟪z, F'.val g⟫_ℂ = ∫ n : N, ⟪z, F.val (g * (n : G))⟫_ℂ ∂μ) ∧
      (∃ W : GKStableSubspaces X.compactAction X.lieAction,
        W.val = LinearMap.ker j ∧ W < ⊤ ∧
        ∀ U : GKStableSubspaces X.compactAction X.lieAction, U < ⊤ → U ≤ W) ∧
      ∃ (Y : GKModule.{u, v, max v w} R) (q : X.Space →ₗ[ℂ] Y.Space),
        X.IsIntertwiner Y q ∧ Function.Surjective q ∧ LinearMap.ker q = LinearMap.ker j ∧
        IsLanglandsQuotient P σ ν Y ∧
        ∀ Z : GKModule.{u, v, max v w} R, IsLanglandsQuotient P σ ν Z → Z.IsEquivalent Y

/-- Two Langlands quotients are equivalent exactly for compact-conjugate data. -/
def LanglandsQuotientInjectiveStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsInnerType →
  ∀ (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (P' : ParabolicPair R) (σ' : HilbertRepresentation.{v, w} P'.zeroLeviSubgroup)
    (ν' : P'.ComplexDual) (Y Y' : GKModule.{u, v, max v w} R),
    IsLanglandsData P σ ν → IsLanglandsData P' σ' ν' →
    IsLanglandsQuotient P σ ν Y → IsLanglandsQuotient P' σ' ν' Y' →
    (Y.IsEquivalent Y' ↔ IsKConjugateLanglandsData P σ ν P' σ' ν')

/-- Every irreducible admissible Harish-Chandra module occurs as a Langlands quotient. -/
def LanglandsQuotientExhaustiveStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsInnerType →
  ∀ Y : GKModule.{u, v, max v w} R, Y.IsIrreducible → Y.IsAdmissible →
    ∃ (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual),
      IsLanglandsData P σ ν ∧ IsLanglandsQuotient P σ ν Y

/-- The largest proper kernel, conjugacy, and exhaustion assertions together. -/
def LanglandsClassificationStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  LanglandsQuotientUniqueStatement.{u, v, w} R ∧
    LanglandsQuotientInjectiveStatement.{u, v, w} R ∧
    LanglandsQuotientExhaustiveStatement.{u, v, w} R

end Langlands.RealReductive
