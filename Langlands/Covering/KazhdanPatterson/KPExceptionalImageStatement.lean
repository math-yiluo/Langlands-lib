import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesIntegral
import Langlands.Covering.KazhdanPatterson.KPRootPowerCharacter
import Langlands.KTheory.HilbertNormResiduePairing
import Langlands.Representation.Category.Subquotients
import Langlands.Representation.Classification.ConstituentRelations

/-! # The exceptional image and its Borel Jacquet module -/

noncomputable section

open CategoryTheory MeasureTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Classification (IsIrreducibleHead IsIrreducibleSocle)

attribute [local instance] trivialCoefficientAction

universe u

/-- The actual smooth image of an intertwining map between principal series, with the
    genuine coefficient action inherited from the target. -/
def kpPrincipalSeriesIntertwinerImage
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {r n : ℕ} {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
    {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
    (hn : (n : F) ≠ 0) {P Q : KPPrincipalSeriesCharacter σ D ε}
    (I : KPPrincipalSeriesIntertwiner hn P Q) : KPGenuineSmoothRep.{u, u} σ D.topology ε := by
  letI := D.topology
  let V := (Q.principalSeries hn).obj
  exact ⟨V.subrepresentation I.range,
    GenuineSmoothRep.property_of_injective (inl σ) ε (V.subtype I.range)
      (V.subtype_injective I.range) (Q.principalSeries hn).property⟩

/-- At fixed cover, exceptional inducing data give a longest-element image that
    is the irreducible socle of the target and the irreducible cosocle of the source.
    Its normalized Borel Jacquet module is the Weyl-twisted torus representation. -/
def KPExceptionalImageAtCover
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v) : Prop :=
  ∀ (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (P : KPPrincipalSeriesCharacter σ D ε),
    IsKPExceptionalCharacter σ H c hA hσ P.centralCharacter →
    ∀ (g : σ.Extension) (hg : projection σ g = GeneralLinear.permutation r F Fin.revPerm),
    letI := D.topology
    let U := kpIntertwiningSubgroup σ D hn g
    letI : MeasurableSpace U := kpIntertwiningBorel σ D hn g
    let Q := P.weylTwist hg
    ∀ (μ : Measure U), μ.IsHaarMeasure →
      (∃ I : KPPrincipalSeriesIntertwiner hn P Q, HasKPIntertwiningIntegral hn P hg μ I) ∧
      ∀ I : KPPrincipalSeriesIntertwiner hn P Q, HasKPIntertwiningIntegral hn P hg μ I →
        let E := kpPrincipalSeriesIntertwinerImage hn I
        IsIrreducibleSocle (Q.principalSeries hn).obj.representation E.obj.representation ∧
        IsIrreducibleHead (P.principalSeries hn).obj.representation E.obj.representation ∧
        Nonempty ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons r)).obj E ≅ Q.torusRepresentation)

/-- Kazhdan–Patterson, Theorem I.2.9(a), (b) and (e), for the parameter `c` cover.
    The actual longest-element standard integral at the exceptional inducing data
    has the distinguished irreducible image and the specified Borel Jacquet module. -/
def KPExceptionalImageStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ) (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
      (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) → 0 < r →
    let hA (a : rootsOfUnity n F) : a ^ n = 1 :=
      Subtype.ext ((mem_rootsOfUnity n (a : Fˣ)).mp a.property)
    let σ := steinbergKPCocycle hc ψ n hn hA H c
    ∀ hσ, KPExceptionalImageAtCover σ H c hn hA hσ

end Langlands.KazhdanPatterson
