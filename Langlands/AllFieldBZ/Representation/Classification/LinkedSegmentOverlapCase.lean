import Langlands.AllFieldBZ.Representation.Classification.LinkedSegmentOverlapAssembly
import Langlands.AllFieldBZ.Representation.Classification.JuxtaposedDecreasingQuotient
import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleJacquetSplit
import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleProductComparison
import Langlands.AllField.Representation.Geometric.IdentityCellQuotientStatement
import Langlands.Representation.Classification.LinkedSegmentOverlapCase

/-! The nonzero map in the overlapping case of Zelevinsky's Proposition 4.6. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AllFieldBZ.Classification.QuotientHom

open Langlands.GeneralLinear Langlands.Geometric CategoryTheory LocalFieldPackage.TopologicalData
open Langlands.Classification.QuotientHom (externalTwoEquiv equiv_surjective
  comp_ne_zero_of_surjective)

universe uF uV

variable {F : LocalFieldPackage.{uF}} {T : F.TopologicalData} {n : ℕ}

private theorem nonempty_productEquivOfShapeEq {m : ℕ} (B B' : BlockShape m) (hB : B' = B)
    (τ : letI := T.topology; ∀ i,
      SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear (B.size i) F.Carrier))
    (σ : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (B'.Levi F.Carrier))
    (hσ : letI := T.topology; HEq σ (FiniteTensor.externalSmoothObject τ :
        SmoothRep.{0,uF,max uF uV} ℂ (B.Levi F.Carrier))) :
    letI := T.topology
    Nonempty ((T.normalizedParabolicInduced B' σ.representation).Equiv
      ((T.normalizedProductInductionFunctor B).obj τ).representation) := by
  let _ := T.topology
  subst B'
  obtain rfl := eq_of_heq hσ
  exact ⟨Representation.Equiv.refl _⟩

namespace OverlapConfig

variable (O : OverlapConfig.{uF,uV} T n)

include O in
private theorem n_pos : 0 < n := by
  have := O.degree_n
  have := O.Δ.degree_pos
  omega

private def unionDatum
    (A₀ : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear O.Δ.degree F.Carrier))
    (π₁ : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear O.init.degree F.Carrier)) :
    SegmentProductDatum.{uV,uF} T O.U.degree :=
  ⟨2, ![O.Δ, O.init], O.hU, O.unionBlocks A₀ π₁⟩

set_option maxHeartbeats 450000 in
private theorem nonempty_unionBlockEquiv
    (A₀ : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear O.Δ.degree F.Carrier))
    (π₁ : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear O.init.degree F.Carrier))
    (π₂ : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear O.term.degree F.Carrier)) :
    letI := T.topology
    Nonempty ((Langlands.AllFieldBZ.Parabolic.RefinedInductionTensor.blockRepresentations F T O.C O.R
        (O.targetFactors A₀ π₁ π₂) (0 : Fin 2)).Equiv
      (O.unionDatum A₀ π₁).induced.representation) :=
  by
    let _ := T.topology
    let τ := O.unionBlocks A₀ π₁
    let σ := O.targetFactors A₀ π₁ π₂ (0 : Fin 2)
    have hShape : O.R (0 : Fin 2) = O.unionShape := rfl
    have hFactor : HEq σ (FiniteTensor.externalSmoothObject τ) := HEq.rfl
    change Nonempty ((T.normalizedParabolicInduced (O.R (0 : Fin 2)) σ.representation).Equiv
      ((T.normalizedProductInductionFunctor O.unionShape).obj τ).representation)
    exact nonempty_productEquivOfShapeEq.{uF,uV} (T := T) _ _ hShape τ σ hFactor

private theorem exists_surjective_of_equiv {G V W X : Type*} [Monoid G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup X] [Module ℂ X]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W} {τ : Representation ℂ G X}
    (e : ρ.Equiv σ) (h : ∃ f : σ.IntertwiningMap τ, Function.Surjective f) :
    ∃ f : ρ.IntertwiningMap τ, Function.Surjective f.toLinearMap := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.comp e.toIntertwiningMap, hf.comp e.surjective⟩

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency.types true in
private theorem exists_unionSurjection
    (hOpp : SegmentOppositeEndpointsStatement.{uF,uV} F T)
    (hpre : O.init.Precedes O.Δ)
    (hrep : O.Δ.IsUnionIntersectionReplacement O.init O.U none)
    (A₀ : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear O.Δ.degree F.Carrier))
    (π₁ : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear O.init.degree F.Carrier))
    (π₂ : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear O.term.degree F.Carrier))
    (hA₀ : T.IsSegmentSocle O.Δ A₀) (hπ₁ : T.IsSegmentSocle O.init π₁)
    (E₀ : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear O.U.degree F.Carrier))
    (hE₀ : T.IsSegmentSocle O.U E₀) :
    letI := T.topology
    ∃ f : (Langlands.AllFieldBZ.Parabolic.RefinedInductionTensor.blockRepresentations F T O.C O.R
        (O.targetFactors A₀ π₁ π₂) (0 : Fin 2)).IntertwiningMap E₀.representation,
      Function.Surjective f.toLinearMap := by
  let _ := T.topology
  let d' := O.unionDatum A₀ π₁
  have hd' : d'.HasSegmentSocles := Fin.forall_fin_two.mpr ⟨hA₀, hπ₁⟩
  have h := exists_surjection_to_juxtaposed_union.{uF,uV} T hOpp O.U d' rfl hd'
    hpre hrep.symm E₀ hE₀
  obtain ⟨e⟩ := O.nonempty_unionBlockEquiv A₀ π₁ π₂
  exact exists_surjective_of_equiv e h

set_option maxHeartbeats 450000 in
set_option backward.isDefEq.respectTransparency.types true in
private def splitEquiv
    (A₁ : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear O.Δ'.degree F.Carrier))
    (π₁ : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear O.init.degree F.Carrier))
    (π₂ : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear O.term.degree F.Carrier))
    (e : letI := T.topology
      ((T.normalizedJacquetFunctor (O.Δ'.splitShape O.q O.hq O.hqm)).obj A₁).representation.Equiv
        (FiniteTensor.externalSmoothObject
          (segmentSplitFactors T O.Δ' O.q O.hq O.hqm π₁ π₂)).representation) :
    letI := T.topology
    O.SplitJacquetEquiv A₁.representation π₁.representation π₂.representation := by
  let _ := T.topology
  let B' := O.Δ'.splitShape O.q O.hq O.hqm
  let X := segmentSplitFactors T O.Δ' O.q O.hq O.hqm π₁ π₂
  let H := fun j : Fin 2 => GeneralLinear (B'.size j) F.Carrier
  let eX : (FiniteTensor.externalSmoothObject X).representation.Equiv
      (O.splitTensorAction π₁.representation π₂.representation) :=
    externalTwoEquiv (H := H) (fun j => (X j).representation)
  let eJ : (T.normalizedJacquet B' A₁.representation).Equiv
      (FiniteTensor.externalSmoothObject X).representation := e
  exact eJ.trans eX


set_option maxHeartbeats 1200000 in
/-- The actual map comes from the identity-cell quotient, followed by the
surjection onto the union block and the equivalence of intersection blocks. -/
theorem exists_ne_zero
    (hOpp : SegmentOppositeEndpointsStatement.{uF,uV} F T)
    (hDiv : DivisibleBlockSegmentJacquetStatement.{uF,uV} F T)
    (hId : Langlands.AllField.Geometric.IdentityCellQuotientStatement.{uF,max uF uV})
    (hpre : O.init.Precedes O.Δ)
    (hrep : O.Δ.IsUnionIntersectionReplacement O.init O.U none)
    (A : letI := T.topology; ∀ i,
      SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear (O.B.size i) F.Carrier))
    (hA₀ : T.IsSegmentSocle O.Δ (A ⟨0, Nat.zero_lt_two⟩))
    (hA₁ : T.IsSegmentSocle O.Δ' (A ⟨1, Nat.one_lt_two⟩))
    (E : letI := T.topology; ∀ j,
      SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear (O.C.size j) F.Carrier))
    (hE₀ : T.IsSegmentSocle O.U (E (0 : Fin 2)))
    (hE₁ : T.IsSegmentSocle O.term (E (1 : Fin 2))) :
    letI := T.topology
    ∃ f : ((T.normalizedProductInductionFunctor O.B).obj A).representation.IntertwiningMap
        ((T.normalizedProductInductionFunctor O.C).obj E).representation, f ≠ 0 := by
  let _ := T.topology
  obtain ⟨π₁, π₂, hπ₁, hπ₂, ⟨ι⟩⟩ := segmentSocleJacquetSplit T hDiv O.Δ'
    (A ⟨1, Nat.one_lt_two⟩) hA₁ O.q O.hq O.hqm
  let E₁ := O.splitEquiv (A ⟨1, Nat.one_lt_two⟩) π₁ π₂ ι
  obtain ⟨η, hη⟩ := hId F.Carrier T n O.n_pos O.B O.C O.S O.R O.hS O.hR
  obtain ⟨f₀, hf₀⟩ := O.exists_unionSurjection hOpp hpre hrep (A ⟨0, Nat.zero_lt_two⟩)
    π₁ π₂ hA₀ hπ₁ (E (0 : Fin 2)) hE₀
  obtain ⟨e₁⟩ := segmentSocle_nonempty_iso hπ₂ hE₁
  let f₁ := SmoothRep.equivOfIso e₁
  have hI₀ : (E (0 : Fin 2)).representation.IsIrreducible := hE₀.choose_spec.2.1
  have hI₁ : (E (1 : Fin 2)).representation.IsIrreducible := hE₁.choose_spec.2.1
  exact O.exists_ne_zero_of_identityPiece A π₁ π₂ E₁ E η (hη _) f₀ hf₀ f₁.toIntertwiningMap
    f₁.surjective hI₀ hI₁

end OverlapConfig

/-- The overlapping case of Ze80 4.6 step (2), for a split `Δ' = init ∪ term` with
`term = J`, `init` juxtaposed with `Δ` and preceding it, and `U = Δ ∪ init`. -/
theorem exists_ne_zero_of_overlap
    (hOpp : SegmentOppositeEndpointsStatement.{uF,uV} F T)
    (hDiv : DivisibleBlockSegmentJacquetStatement.{uF,uV} F T)
    (hId : Langlands.AllField.Geometric.IdentityCellQuotientStatement.{uF,max uF uV})
    (d : T.SegmentProductDatum.{uV, uF} n) (h₂ : d.length = 2)
    (hd : d.HasSegmentSocles) (U J : Segment.{uV, uF} T)
    (e : T.SegmentProductDatum.{uV, uF} n)
    (q : ℕ) (hq : 0 < q) (hqm : q < (d.segments ⟨1, by omega⟩).length)
    (hJ : (d.segments ⟨1, by omega⟩).terminal q hqm = J)
    (hpre : ((d.segments ⟨1, by omega⟩).initial q hq).Precedes (d.segments ⟨0, by omega⟩))
    (hrep : (d.segments ⟨0, by omega⟩).IsUnionIntersectionReplacement
      ((d.segments ⟨1, by omega⟩).initial q hq) U none)
    (hdeg : U.degree = (d.segments ⟨0, by omega⟩).degree +
      ((d.segments ⟨1, by omega⟩).initial q hq).degree)
    (he : List.ofFn e.segments = [U, J]) (he' : e.HasSegmentSocles) :
    letI := T.topology
    ∃ f : d.induced.representation.IntertwiningMap e.induced.representation, f ≠ 0 := by
  let := T.topology
  obtain ⟨l, segs, hsum, blocks⟩ := d
  obtain rfl : l = 2 := h₂
  obtain ⟨l', segs', hsum', E⟩ := e
  have hl' : l' = 2 := by simpa using congrArg List.length he
  subst hl'
  have hsegs' : segs' = ![U, J] := List.ofFn_injective (he.trans (by simp))
  subst hsegs'
  subst hJ
  let O : OverlapConfig.{uF, uV} T n :=
    { Δ := segs ⟨0, Nat.zero_lt_two⟩
      Δ' := segs ⟨1, Nat.one_lt_two⟩
      U := U
      q := q
      hq := hq
      hqm := hqm
      hn := by
        rw [Fin.sum_univ_two] at hsum ⊢
        exact hsum
      hU := by
        rw [Fin.sum_univ_two]
        exact hdeg.symm }
  let A : ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (O.B.size i) F.Carrier) :=
    Fin.cons (α := fun i : Fin 2 =>
        SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (O.B.size i) F.Carrier))
      (blocks ⟨0, Nat.zero_lt_two⟩)
      (Fin.cons (α := fun i : Fin 1 =>
          SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (O.B.size i.succ) F.Carrier))
        (blocks ⟨1, Nat.one_lt_two⟩) finZeroElim)
  let d₂ : T.SegmentProductDatum.{uV, uF} n := ⟨2, ![O.Δ, O.Δ'], O.hn, A⟩
  have hd₂ : d₂.HasSegmentSocles := Fin.forall_fin_two.mpr ⟨hd 0, hd 1⟩
  obtain ⟨ι⟩ := SegmentProductDatum.nonempty_iso_of_ofFn_segments_eq
    (d₁ := ⟨2, segs, hsum, blocks⟩) (d₂ := d₂)
    (congrArg List.ofFn (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))) hd hd₂
  obtain ⟨f, hf⟩ := O.exists_ne_zero hOpp hDiv hId hpre hrep A (hd 0) (hd 1) E
    (he' 0) (he' 1)
  exact ⟨f.comp (SmoothRep.equivOfIso ι).toIntertwiningMap,
    comp_ne_zero_of_surjective hf _ (equiv_surjective (SmoothRep.equivOfIso ι))⟩

end Langlands.AllFieldBZ.Classification.QuotientHom
