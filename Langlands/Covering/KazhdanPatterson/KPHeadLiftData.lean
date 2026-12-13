import Langlands.Covering.KazhdanPatterson.KPCharacterLiftTransport
import Langlands.AllFieldBZ.Representation.Classification.SegmentHeadSquareIntegrableStatement
import Langlands.Group.GL.RankReindex

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory MeasureTheory
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Classification (HasScalarCharacter)
open AllFieldBZ.LocalFieldPackage.TopologicalData (Segment IsSegmentHead)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

/-- The initial datum and the length determine a segment. Transport the lift to any
head of that segment, including when the rank is given by a propositional equality. -/
theorem IsKPCharacterLift.of_head_data (hGL : AllFieldBZ.SegmentHeadSquareIntegrableStatement)
    {r : ℕ} {hn : (n : F) ≠ 0} {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
    {K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
    {D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H c)))}
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
    {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (K.pointwiseMul (determinantTwist H c)).Extension V} :
    let T : (AllFieldBZ.LocalFieldPackage.ofField F).TopologicalData := LocalFieldData.ofInstances F
    ∀ (Δ' Δ : Segment.{0, 0} T), Δ.base = Δ'.base → Δ.length = Δ'.length →
    ∀ (h' : r = Δ'.degree) (h : r = Δ.degree)
      (π' : SmoothRep.{0, 0, 0} ℂ (GeneralLinear Δ'.degree F))
      (π : SmoothRep.{0, 0, 0} ℂ (GeneralLinear Δ.degree F)),
      IsSegmentHead T Δ' π' → IsSegmentHead T Δ π →
      IsKPCharacterLift hn K H c D ε ρ
        (π'.representation.comp (GeneralLinear.reindex (finCongr h')).toMonoidHom) →
      IsKPCharacterLift hn K H c D ε ρ
        (π.representation.comp (GeneralLinear.reindex (finCongr h)).toMonoidHom) := by
  intro T Δ' Δ hb hl h' h π' π hπ' hπ hx
  have he : Δ = Δ' := by
    cases Δ; cases Δ'
    simp only [Segment.mk.injEq]
    exact ⟨hb, hl⟩
  subst Δ' r
  rw [GeneralLinear.reindex_finCongr_rfl] at hx ⊢
  obtain ⟨e⟩ := (hGL F).2.2.2.1 Δ π' π hπ' hπ
  exact hx.of_equiv_right e

end Langlands.KazhdanPatterson
