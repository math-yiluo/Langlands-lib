import Langlands.Representation.Classification.MultisegmentHeadExhaustionProof
import Langlands.Representation.Classification.MultisegmentConstituentContragredientProof
import Langlands.Representation.Classification.OrderedSegmentSquareIntegrableConversionProof
import Langlands.Representation.Classification.SquareIntegrableLanglandsClassificationReduction

/-! # Square-integrable data of an irreducible representation and of its contragredient -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open CategoryTheory GeneralLinear PadicField.TopologicalData Classification

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (T : F.TopologicalData)

/-- Rank isomorphism is preserved by the smooth contragredient. -/
theorem RankIso.contragredient {m m' : ℕ}
    {A : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear m F.Carrier)}
    {B : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear m' F.Carrier)}
    (h : letI := T.topology; RankIso A B) :
    letI := T.topology
    letI : ∀ k : ℕ, IsTopologicalGroup (GeneralLinear k F.Carrier) :=
      fun k => T.generalLinearTopologicalGroup k
    RankIso A.contragredient B.contragredient := by
  let := T.topology
  let : ∀ k : ℕ, IsTopologicalGroup (GeneralLinear k F.Carrier) :=
    fun k => T.generalLinearTopologicalGroup k
  obtain ⟨h, ⟨e⟩⟩ := h
  subst h
  exact RankIso.of_iso (SmoothRep.contragredientIso e).symm

/-- Equal indices give rank-isomorphic contragredient blocks. -/
theorem rankIso_contragredient_of_eq {n : ℕ} :
    letI := T.topology
    letI : ∀ k : ℕ, IsTopologicalGroup (GeneralLinear k F.Carrier) :=
      fun k => T.generalLinearTopologicalGroup k
    ∀ (D : T.SegmentProductDatum.{max uF uV, uF} n) {j k : Fin D.length}, j = k →
      RankIso (D.blocks j).contragredient (D.blocks k).contragredient := by
  let := T.topology
  intro D j k h
  subst h
  exact RankIso.refl _

set_option maxHeartbeats 1000000 in
/-- **Square-integrable data of `π` and of its contragredient.** Let `π` be an
irreducible smooth representation of `GL_n(F)` with `n > 0`. There are essentially
square-integrable Langlands data `d` of `π` and `d'` of the smooth contragredient
`π̃`, with a bijection `a` of their blocks such that the block `a i` of `d'` is
isomorphic to the contragredient of the block `i` of `d`. -/
theorem exists_squareIntegrableData_contragredient {n : ℕ} (hn : 0 < n)
    (π : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (hπ : letI := T.topology; Representation.IsIrreducible π.representation) :
    letI := T.topology
    letI : ∀ k : ℕ, IsTopologicalGroup (GeneralLinear k F.Carrier) :=
      fun k => T.generalLinearTopologicalGroup k
    ∃ (d d' : T.SquareIntegrableLanglandsDatum.{max uF uV, uF} n)
      (a : Fin d.shape.length ≃ Fin d'.shape.length),
      d.IsLanglandsQuotient π ∧ d'.IsLanglandsQuotient π.contragredient ∧
        ∀ i, RankIso (d.blocks i).contragredient (d'.blocks (a i)) := by
  let := T.topology
  let : ∀ k : ℕ, IsTopologicalGroup (GeneralLinear k F.Carrier) :=
    fun k => T.generalLinearTopologicalGroup k
  obtain ⟨_, -, D, -, hD⟩ := multisegmentHeadExhaustion.{uF, uV} F T n π hπ
  have hD' := SegmentProductDatum.IsLanglandsHead.contragredient D hn hD
  obtain ⟨d, ⟨φ⟩, σ₁, h₁⟩ :=
    orderedSegmentSquareIntegrableConversion.{uF, uV} F T n hn D hD.1 hD.2.1
  obtain ⟨d', ⟨φ'⟩, σ₂, h₂⟩ :=
    orderedSegmentSquareIntegrableConversion.{uF, uV} F T n hn D.dualReverse hD'.1 hD'.2.1
  have hq : d.IsLanglandsQuotient π := by
    obtain ⟨hirr, q, hq, -⟩ := hD.2.2
    exact IsIrreducibleQuotient.of_equiv (SmoothRep.equivOfIso φ) ⟨hirr, q, hq⟩
  have hq' : d'.IsLanglandsQuotient π.contragredient := by
    obtain ⟨hirr, q, hq, -⟩ := hD'.2.2
    exact IsIrreducibleQuotient.of_equiv (SmoothRep.equivOfIso φ') ⟨hirr, q, hq⟩
  refine ⟨d, d', σ₁.symm.trans (Fin.revPerm.trans σ₂), hq, hq', fun i => ?_⟩
  -- The block `i` of `d` is the block `σ₁⁻¹ i` of `D`.
  have hi : RankIso (D.blocks (σ₁.symm i)) (d.blocks i) := by
    have h := h₁ (σ₁.symm i)
    rw [Equiv.apply_symm_apply] at h
    exact h
  have hc := (RankIso.contragredient F T hi).symm
  have hrev := rankIso_contragredient_of_eq F T D (Fin.rev_rev (σ₁.symm i)).symm
  exact hc.trans (hrev.trans (h₂ (σ₁.symm i).rev))

end Langlands.NormalizedIntertwining
