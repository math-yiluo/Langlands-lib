import Langlands.AllFieldBZ.Representation.Classification.JuxtaposedJacquetCover
import Langlands.AllFieldBZ.Representation.Classification.JuxtaposedJacquetPositivity
import Langlands.AllFieldBZ.Representation.Classification.JuxtaposedShuffleDistinct
import Langlands.AllFieldBZ.Representation.Classification.TwoSegmentShuffleAssembly
import Langlands.Representation.Classification.JuxtaposedSupportLattice

/-! Uniqueness and separation of the proper subrepresentation in the juxtaposed case. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000

open Representation CategoryTheory

namespace Langlands.AllFieldBZ.Classification.JuxtaposedShuffle

open Langlands.GeneralLinear LocalFieldPackage.TopologicalData
open Langlands.Classification (shuffleExponent)
open Langlands.Classification.JuxtaposedShuffle (initShuffle idShuffle initShuffle_ne_idShuffle
  card_initShuffle card_idShuffle hasMultiplicityFreeCompositionSeries_of_le_one eq_of_ne_bot_of_ne_top)
open Langlands.AllFieldBZ.Classification.SegmentFullJacquet (twistedFactor)
open Langlands.AllFieldBZ.CuspidalSupport.JacquetLength (normalizedJacquetEquiv)

universe uF uV uW

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

/-- Under the shuffle count, the normalized Jacquet module of `⟨Δ₀⟩ × ⟨Δ₁⟩` along
the uniform shape has a multiplicity-free composition series. -/
theorem hasMultiplicityFreeCompositionSeries_jacquet
    (hS1 : TwoSegmentSocleShuffleJacquetStatement.{uF,uV,max uF uV} T)
    (ρ : CuspidalDatum.{uV, uF} T)
    (A : letI := T.topology; SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := ρ.rank))
    (hA : ρ.IsRepresentedBy A) (q l : ℕ)
    (d : T.SegmentProductDatum.{uV, uF} ((q + l) * ρ.rank)) (h₂ : d.length = 2)
    (hd : d.HasSegmentSocles)
    (hb₀ : (d.segments ⟨0, by omega⟩).base = ρ.twist l)
    (hl₀ : (d.segments ⟨0, by omega⟩).length = q)
    (hb₁ : (d.segments ⟨1, by omega⟩).base = ρ.twist 0)
    (hl₁ : (d.segments ⟨1, by omega⟩).length = l) :
    letI := T.topology
    HasMultiplicityFreeCompositionSeries (Rep.of ((T.normalizedJacquetFunctor
      (BlockShape.uniform (q + l) ρ.rank ρ.rank_pos)).obj d.induced).representation) := by
  let := T.topology
  have h := hS1 ρ A (l : ℝ) 0 q l d h₂ hA hd hb₀ hl₀ hb₁ hl₁
  obtain ⟨s, hs⟩ := h.1
  refine hasMultiplicityFreeCompositionSeries_of_le_one _ s hs fun τ hτ m hm => ?_
  rw [(h.2 τ.V τ.ρ hτ m).1 hm]
  refine Finite.card_le_one_iff_subsingleton.2 ⟨fun ⟨S, hS, ⟨e⟩⟩ ⟨S', hS', ⟨e'⟩⟩ => ?_⟩
  exact Subtype.ext (eq_of_shuffleTensor_equiv T ρ.rank_pos A hS hS' (e.trans e'.symm))

/-- **At most one nonzero proper subrepresentation.** Assume the shuffle count of
`TwoSegmentSocleShuffleJacquetStatement`. Then two subrepresentations of `⟨Δ₀⟩ × ⟨Δ₁⟩` that are neither
`⊥` nor `⊤` are equal. -/
theorem eq_of_ne_bot_of_ne_top_induced
    (hS1 : TwoSegmentSocleShuffleJacquetStatement.{uF,uV,max uF uV} T)
    (ρ : CuspidalDatum.{uV, uF} T)
    (A : letI := T.topology; SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := ρ.rank))
    (hA : ρ.IsRepresentedBy A) (q l : ℕ)
    (d : T.SegmentProductDatum.{uV, uF} ((q + l) * ρ.rank)) (h₂ : d.length = 2)
    (hd : d.HasSegmentSocles)
    (hb₀ : (d.segments ⟨0, by omega⟩).base = ρ.twist l)
    (hl₀ : (d.segments ⟨0, by omega⟩).length = q)
    (hb₁ : (d.segments ⟨1, by omega⟩).base = ρ.twist 0)
    (hl₁ : (d.segments ⟨1, by omega⟩).length = l)
    (X Y : letI := T.topology; Subrepresentation d.induced.representation)
    (hX₀ : X ≠ ⊥) (hX₁ : X ≠ ⊤) (hY₀ : Y ≠ ⊥) (hY₁ : Y ≠ ⊤) :
    X = Y := by
  let := T.topology
  let C := BlockShape.uniform (q + l) ρ.rank ρ.rank_pos
  have hπ : IsSmooth d.induced.representation := d.induced.property
  obtain ⟨i, hi⟩ := exists_injective_initShuffle T ρ A hA q l d h₂ hd hb₀ hl₀ hb₁ hl₁
  have hq : 0 < q := hl₀ ▸ (d.segments ⟨0, by omega⟩).length_pos
  have hσ := (Langlands.AllFieldBZ.CuspidalSupport.glCuspidalTensor F T ((q + l) * ρ.rank) (Nat.mul_pos (by omega) ρ.rank_pos) C
    (fun k => twistedFactor T A
      (shuffleExponent (m := q + l) (initShuffle q l) (l : ℝ) 0 k))).2.2
  have hpos := nontrivial_jacquet_stepQuotient T ρ.rank_pos
    (FiniteTensor.externalSmoothObject
      (shuffleFactors T A (initShuffle q l) l 0)) hσ i hi
  exact eq_of_ne_bot_of_ne_top (Rep.of ((T.normalizedJacquetFunctor C).obj d.induced).representation)
    (hasMultiplicityFreeCompositionSeries_jacquet T hS1 ρ A hA q l d h₂ hd hb₀ hl₀ hb₁ hl₁)
    (jacquetImage T C) (jacquetImage_strictMono T C hπ hpos) (jacquetImage_inf T C hπ)
    (fun τ => Nonempty ((FiniteTensor.externalSmoothObject
        (shuffleFactors T A (idShuffle q l) l 0)).representation.Equiv
          τ.ρ))
    (fun _ _ ⟨e⟩ ⟨e'⟩ => ⟨e.symm.trans e'⟩)
    (fun τ hτ hb Z hZ => mem_jordanHolderSupport_jacquetImage_of_ne_id T hS1 ρ A hA q l d h₂
      hd hb₀ hl₀ hb₁ hl₁ τ hτ hb Z hZ)
    hX₀ hX₁ hY₀ hY₁

/-- **Separation from the union.** Let `σ` be a representation of `GL_((q+l) r)` whose
normalized Jacquet module along the uniform shape is equivalent to the identity
shuffle tensor. No nonzero
subrepresentation of `⟨Δ₀⟩ × ⟨Δ₁⟩` is equivalent to `σ`. -/
theorem not_nonempty_equiv_of_ne_bot
    (ρ : CuspidalDatum.{uV, uF} T)
    (A : letI := T.topology; SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := ρ.rank))
    (hA : ρ.IsRepresentedBy A) (q l : ℕ) (hq : 0 < q) (hl : 0 < l)
    (d : T.SegmentProductDatum.{uV, uF} ((q + l) * ρ.rank)) (h₂ : d.length = 2)
    (hd : d.HasSegmentSocles)
    (hb₀ : (d.segments ⟨0, by omega⟩).base = ρ.twist l)
    (hl₀ : (d.segments ⟨0, by omega⟩).length = q)
    (hb₁ : (d.segments ⟨1, by omega⟩).base = ρ.twist 0)
    (hl₁ : (d.segments ⟨1, by omega⟩).length = l)
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ (GeneralLinear ((q + l) * ρ.rank) F.Carrier) W)
    (hσ : letI := T.topology
      Nonempty ((T.normalizedJacquet (BlockShape.uniform (q + l) ρ.rank ρ.rank_pos) σ).Equiv
        (FiniteTensor.externalSmoothObject
          (shuffleFactors T A (idShuffle q l) l 0)).representation))
    (X : letI := T.topology; Subrepresentation d.induced.representation) (hX : X ≠ ⊥) :
    ¬ Nonempty (X.toRepresentation.Equiv σ) := by
  let _ := T.topology
  rintro ⟨E⟩
  obtain ⟨Eσ⟩ := hσ
  let C := BlockShape.uniform (q + l) ρ.rank ρ.rank_pos
  obtain ⟨g, hg⟩ := exists_ne_zero_jacquet_hom_shuffle T ρ A hA q l d h₂ hd hb₀ hl₀ hb₁ hl₁
    (initShuffle q l) (card_initShuffle q l) (initShuffle_ne_idShuffle hq hl) X hX
  let JE := normalizedJacquetEquiv T C E
  let R (S : Finset (Fin (q + l))) :=
    (FiniteTensor.externalSmoothObject (shuffleFactors T A S (l : ℝ) 0)).representation
  let f : (R (idShuffle q l)).IntertwiningMap (R (initShuffle q l)) :=
    g.comp (JE.symm.toIntertwiningMap.comp Eσ.symm.toIntertwiningMap)
  have hf : f ≠ 0 := by
    intro h
    apply hg
    refine DFunLike.ext _ _ fun x => ?_
    have hx := DFunLike.congr_fun h (Eσ (JE x))
    change g (JE.symm (Eσ.symm (Eσ (JE x)))) = 0 at hx
    rw [Representation.Equiv.symm_apply_apply, Representation.Equiv.symm_apply_apply] at hx
    exact hx
  have hirr : ∀ S, IsIrreducible (R S) := fun S =>
    TwoSegmentShuffle.shuffleTensor_isIrreducible F T ρ.rank_pos A (q + l) (by omega) S l 0
  let _ : IsIrreducible (R (idShuffle q l)) := hirr (idShuffle q l)
  let _ : IsIrreducible (R (initShuffle q l)) := hirr (initShuffle q l)
  have hbij := (IsIrreducible.bijective_or_eq_zero f).resolve_right hf
  exact initShuffle_ne_idShuffle hq hl (eq_of_shuffleTensor_equiv T ρ.rank_pos A
    (card_initShuffle q l) (card_idShuffle q l) (IntertwiningMap.ofBijective f hbij).symm)

end Langlands.AllFieldBZ.Classification.JuxtaposedShuffle
