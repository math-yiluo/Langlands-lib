import Langlands.AllFieldBZ.Representation.Classification.JuxtaposedUniqueProperSub
import Langlands.AllFieldBZ.Representation.Classification.JuxtaposedDecreasingQuotient
import Langlands.AllFieldBZ.Representation.Classification.LinkedSegmentSocleReverseProductQuotientHomCheckedClosure
import Langlands.AllFieldBZ.Representation.Classification.SegmentFullJacquetProof
import Langlands.Representation.Classification.JuxtaposedConditionalAssembly
import Langlands.Representation.Classification.LinkedSegmentOverlapAssembly
import Langlands.Representation.Filtration.MultiplicityAdditivityProof

/-! Zelevinsky's two-factor filtration for juxtaposed segments over a local field. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Representation

namespace Langlands.AllFieldBZ.Classification

open JuxtaposedShuffle
open Langlands.GeneralLinear LocalFieldPackage.TopologicalData
open Langlands.Classification.JuxtaposedShuffle (idShuffle shuffleExponent_idShuffle
  topSubrepresentationEquiv subrepresentation_ne_bot_of_isIrreducible
  eq_bot_or_eq_of_le_isIrreducible)
open Langlands.Classification.QuotientHom (nontrivial_of_isIrreducible
  ne_zero_of_surjective_of_nontrivial)
open Langlands.AllFieldBZ.Classification.SegmentFullJacquet (twistedFactor)
open Langlands.AllFieldBZ.Classification.TwoSegmentShuffle (segment_jacquet_equiv)

private theorem filtration_of_surjection
    {G V W : Type*} [Monoid G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (f : ρ.IntertwiningMap σ) (hf : Function.Surjective f) (hirr : σ.IsIrreducible)
    (huniq : ∀ X Y : Subrepresentation ρ, X ≠ ⊥ → X ≠ ⊤ → Y ≠ ⊥ → Y ≠ ⊤ → X = Y)
    (hsep : ∀ X : Subrepresentation ρ, X ≠ ⊥ → ¬ Nonempty (X.toRepresentation.Equiv σ)) :
    ∃ s : ObjectRepFiltration (Rep.of ρ) 2,
      s.HasSimpleFactors ∧ Nonempty ((s.gradedRepresentation 1).ρ.Equiv σ) ∧
        ¬ Nonempty ((s.gradedRepresentation 0).ρ.Equiv σ) ∧
        ∀ X : Subrepresentation ρ, X.toRepresentation.IsIrreducible → X = s.subrepresentation 1 := by
  let K := f.ker
  have hf₀ := ne_zero_of_surjective_of_nontrivial (nontrivial_of_isIrreducible hirr) f hf
  have hK₁ : K ≠ ⊤ := LengthTwo.ker_ne_top_of_ne_zero f hf₀
  have hK₀ : K ≠ ⊥ := by
    intro h
    have hinj : Function.Injective f.toLinearMap :=
      LinearMap.ker_eq_bot.mp (congrArg Subrepresentation.toSubmodule h)
    let e : ρ.Equiv σ := .mk (LinearEquiv.ofBijective f.toLinearMap ⟨hinj, hf⟩) f.isIntertwining'
    exact hsep ⊤ (LengthTwo.bot_ne_top_of_ne_zero f hf₀).symm
      ⟨(topSubrepresentationEquiv ρ).trans e⟩
  have hcov₀ : ⊥ ⋖ K := ⟨bot_lt_iff_ne_bot.2 hK₀, fun X hX₀ hXK =>
    hXK.ne (huniq X K hX₀.ne' (hXK.trans_le le_top).ne hK₀ hK₁)⟩
  have hcov₁ : K ⋖ ⊤ := ⟨lt_top_iff_ne_top.2 hK₁, fun X hKX hX₁ =>
    hKX.ne' (huniq X K (bot_le.trans_lt hKX).ne' hX₁.ne hK₀ hK₁)⟩
  let i : K.toRepresentation.IntertwiningMap ρ :=
    ⟨K.toSubmodule.subtype, fun _ => rfl⟩
  have hex : LinearMap.range i.toLinearMap = LinearMap.ker f.toLinearMap :=
    K.toSubmodule.range_subtype
  have hr : i.range = K := Subrepresentation.toSubmodule_injective hex
  obtain ⟨e₀, e₁⟩ := MultiplicityAdditivityProof.two_step_equivs
    (A := Rep.of K.toRepresentation) (B := Rep.of ρ) (C := Rep.of σ)
    i f Subtype.val_injective hf hex
  rw [hr] at e₀ e₁
  refine ⟨LengthTwo.twoStep K, LengthTwo.twoStep_hasSimpleFactors hcov₀ hcov₁, e₁, ?_, ?_⟩
  · rintro ⟨E⟩
    exact hsep K hK₀ ⟨e₀.some.symm.trans E⟩
  · intro X hX
    have hX₀ := subrepresentation_ne_bot_of_isIrreducible hX
    have hX₁ : X ≠ ⊤ := by
      rintro rfl
      rcases eq_bot_or_eq_of_le_isIrreducible hX (le_top : K ≤ ⊤) with h | h
      · exact hK₀ h
      · exact hK₁ h
    exact huniq X K hX₀ hX₁ hK₀ hK₁

universe uF uV

variable (F : LocalFieldPackage.{uF}) (T : F.TopologicalData)

set_option maxHeartbeats 1300000 in
/-- A juxtaposed pair in reverse order has a unique proper nonzero
subrepresentation and its simple quotient is the socle of the union. -/
theorem juxtaposedSegmentSocleReverseProductStructure :
    JuxtaposedSegmentSocleReverseProductStructure.{uF,uV} F T := by
  let _ := T.topology
  have h31 := segmentFullJacquet.{uF,uV} F T
  have hCount := TwoSegmentShuffle.twoSegmentSocleShuffleJacquet.{uF,uV,max uF uV} F T h31
  have hQuot := linkedSegmentSocleReverseProductQuotientHom.{uF,uV} F T
  intro n d h₂ hd hp hjuxt
  obtain ⟨m, segments, hsum, blocks⟩ := d
  change m = 2 at h₂
  subst m
  let earlier := segments (1 : Fin 2)
  let later := segments (0 : Fin 2)
  change earlier.Precedes later at hp
  change earlier.IsJuxtaposed later at hjuxt
  obtain ⟨U, hU₀⟩ := hjuxt.1.2.2
  have hs : earlier.IsUnionIntersectionReplacement later U none :=
    ⟨hU₀, Set.disjoint_iff_inter_eq_empty.mp hjuxt.2⟩
  obtain ⟨hbase, hcut, hlen, _, hrl⟩ := QuotientHom.juxtaposed_union_coordinates T hp hs
  let ρ := earlier.base
  let q := later.length
  let l := earlier.length
  have hq : 0 < q := later.length_pos
  have hl : 0 < l := earlier.length_pos
  let union : Segment.{uV,uF} T := ⟨ρ, q + l, Nat.add_pos_left hq l⟩
  have hU : U = union := QuotientHom.eq_of_base_length T hbase hlen
  subst U
  have hb₀ : later.base = ρ.twist l := hcut.symm
  have hb₁ : earlier.base = ρ.twist 0 := (CuspidalDatum.twist_zero ρ).symm
  have hn : n = (q + l) * ρ.rank := by
    rw [← hsum, Fin.sum_univ_two, add_mul]
    change q * later.rank + l * ρ.rank = q * ρ.rank + l * ρ.rank
    rw [hrl]
  subst hn
  let d : SegmentProductDatum.{uV,uF} T union.degree := ⟨2, segments, hsum, blocks⟩
  obtain ⟨A, hA⟩ := Quotient.exists_rep ρ.cls
  obtain ⟨π, hπ⟩ := segmentSocleExistence.{uF,uV} T union
  have hirr : π.representation.IsIrreducible := hπ.choose_spec.2.1
  let e : SegmentProductDatum.{uV,uF} T union.degree :=
    ⟨1, fun _ => union, by simp, fun _ => π⟩
  have helist : List.ofFn e.segments = [union] := by simp [e, List.ofFn_succ]
  have hesoc : e.HasSegmentSocles := fun _ => hπ
  let ε : e.induced.representation.Equiv π.representation :=
    SmoothRep.equivOfIso (SegmentProductOrderedAssembly.singletonIso e rfl ⟨0, Nat.one_pos⟩)
  have heirr := LengthTwo.isIrreducible_of_equiv ε.symm hirr
  obtain ⟨f, hf⟩ := hQuot union.degree d rfl hd hp union none e hs.symm helist hesoc
  have hrange : f.range = ⊤ :=
    (heirr.eq_bot_or_eq_top f.range).resolve_left (LengthTwo.range_ne_bot_of_ne_zero f hf)
  have hsurj : Function.Surjective f := fun y =>
    (IntertwiningMap.mem_range _ _ f y).mp (hrange ▸ LengthTwo.mem_top y)
  let C := BlockShape.uniform (q + l) ρ.rank ρ.rank_pos
  have hJ : Nonempty ((T.normalizedJacquet C π.representation).Equiv
      (FiniteTensor.externalSmoothObject (shuffleFactors T A (idShuffle q l) l 0)).representation) := by
    apply segment_jacquet_equiv F T h31 A hA 0 union hb₁ π hπ C (fun _ => rfl)
      (shuffleFactors T A (idShuffle q l) l 0)
    intro i
    change Nonempty ((twistedFactor T A (Langlands.Classification.shuffleExponent
      (idShuffle q l) l 0 i)).obj ≅ (twistedFactor T A (0 + ((i : ℕ) : ℝ))).obj)
    rw [shuffleExponent_idShuffle, zero_add]
    exact ⟨Iso.refl _⟩
  obtain ⟨s, hsimple, ⟨e₁⟩, hne, hsub⟩ :=
    filtration_of_surjection (ε.toIntertwiningMap.comp f) (ε.surjective.comp hsurj) hirr
    (eq_of_ne_bot_of_ne_top_induced T hCount ρ A hA q l d rfl hd hb₀ rfl hb₁ rfl)
    (not_nonempty_equiv_of_ne_bot T ρ A hA q l hq hl d rfl hd hb₀ rfl hb₁ rfl π.representation hJ)
  have hne' : ¬ Nonempty ((s.gradedRepresentation 0).ρ.Equiv e.induced.representation) := by
    rintro ⟨E⟩
    exact hne ⟨E.trans ε⟩
  exact ⟨union, none, e, hs.symm, helist, hesoc, heirr,
    s, hsimple, ⟨e₁.trans ε.symm⟩, hne', hsub⟩

end Langlands.AllFieldBZ.Classification
