import Langlands.BaseChange.InducedCharacterFormulaStatement
import Langlands.Covering.KazhdanPatterson.CoverInductionGrowth

/-! # Character values of normalized induction on a finite central cover of GL -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open JacquetLanglands (HasCharacterValue IsRegularSemisimple)
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap)

attribute [local instance] trivialCoefficientAction

universe u v

/-- The cover analogue of `BaseChange.InducedCharacterFormulaStatement`, generalizing the
first equality in the proof of Zou, Proposition 3.10 (1), p. 13. At any lift of a regular
semisimple element the character of normalized induction is the sum of the given covered
Levi character values, weighted by the inverse square roots of the absolute relative
discriminants. The conjugations take place in the extension. -/
def KPCoverInducedCharacterFormulaStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) (hn : (n : F) ≠ 0) (r : ℕ), 0 < r →
    ∀ (B : BlockShape r) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
      (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (τ : KPGenuineLeviSmoothRep.{v, u} σ D.topology ε B),
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    haveI : LocallyCompactSpace (leviPreimage B σ) :=
      (kpParabolicTriple σ D hn B).closed_M.locallyCompactSpace
    ∀ (hτ : τ.obj.IsAdmissible) (γ : GeneralLinear r F), IsRegularSemisimple γ →
      ∀ (γt : σ.Extension) (hγt : projection σ γt = γ)
        (k : ℕ) (m : Fin k → B.Levi F), BaseChange.IsLeviClassSystem B γ m →
      ∀ (g : Fin k → GeneralLinear r F) (hg : ∀ j, (g j)⁻¹ * γ * g j = B.leviEmbedding F (m j))
        (a : Fin k → ℂ),
        (∀ j, HasCharacterValue τ.obj.representation hτ
          ⟨(sectionMap σ (g j))⁻¹ * γt * sectionMap σ (g j), by
            refine ⟨m j, ?_⟩
            rw [map_mul, map_mul, map_inv, projection_sectionMap, hγt, hg]⟩ (a j)) →
        HasCharacterValue ((kpNormalizedInduction σ D hn ε B).obj τ).obj.representation
          (isAdmissible_kpNormalizedInduction σ D hn B ε τ hτ) γt
          (∑ j, BaseChange.relativeDiscriminantWeight B (m j) * a j)

end Langlands.KazhdanPatterson
