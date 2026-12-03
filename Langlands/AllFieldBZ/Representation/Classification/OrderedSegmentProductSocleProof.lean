import Langlands.AllFieldBZ.Representation.Classification.CuspidalIntegralTwistFreenessProof
import Langlands.AllFieldBZ.Representation.Classification.OrderedSegmentProductSocleStatement
import Langlands.AllFieldBZ.Representation.Classification.SegmentInitialTruncationOrder
import Langlands.AllFieldBZ.Representation.Classification.SegmentProductRankZero
import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleProductHighestDerivativeProof
import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleProductHomogeneityCheckedClosure
import Langlands.AllFieldBZ.Representation.Derivative.HomogeneousStrongIndecomposability
import Langlands.AllFieldBZ.Representation.Derivative.ProductVanishing
import Langlands.AllFieldBZ.Representation.Derivative.RestrictionBridge
import Langlands.HarmonicAnalysis.AdditiveCharacterExists
import Langlands.Representation.Classification.StrongIndecomposabilityLatticeTransferProof
import Langlands.Representation.Filtration.RepresentationLength
import Langlands.Representation.IrreducibleLine

/-! The socle theorem for an ordered product of actual segment socles. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open CategoryTheory

namespace Langlands.AllFieldBZ.Classification

open LocalFieldPackage.TopologicalData Langlands.GeneralLinear Langlands.AllFieldBZ.Derivative
open Langlands.Classification (IsIrreducibleSocle IsStronglyIndecomposable
  strongIndecomposabilitySocle stronglyIndecomposable_iff_of_orderIso)

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

private theorem stronglyIndecomposable_of_iso
    {G : Type uF} [Group G] [TopologicalSpace G]
    {A B : SmoothRep.{0,uF,max uF uV} ℂ G}
    (e : A ≅ B) (hB : IsStronglyIndecomposable B.representation) :
    IsStronglyIndecomposable A.representation := by
  let e' := (Subrepresentation.subrepresentationSubmoduleOrderIso
    (ρ := A.representation)).trans
      ((Submodule.orderIsoMapComap (Langlands.repAsModuleEquiv (SmoothRep.equivOfIso e))).trans
        (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := B.representation)).symm)
  exact (stronglyIndecomposable_iff_of_orderIso e').mpr hB

private theorem irreducible_self_socle {G : Type uF} [Group G]
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (hρ : ρ.IsIrreducible) : IsIrreducibleSocle ρ ρ := by
  let := hρ
  refine ⟨hρ, Representation.IntertwiningMap.id ρ, Function.injective_id, ?_⟩
  intro W _ _ π hπ j hj
  let := hπ
  let : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) π.asModule
  have hj0 : j ≠ 0 := by
    intro hzero
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    apply hw
    apply hj
    rw [hzero]
    rfl
  have hsurj := (Representation.IsIrreducible.surjective_or_eq_zero j).resolve_right hj0
  exact (LinearMap.range_eq_top.mpr hsurj).trans
    (LinearMap.range_eq_top.mpr Function.surjective_id).symm

private theorem empty_product_finrank (d : SegmentProductDatum.{uV,uF} T 0) :
    letI := T.topology; Module.finrank ℂ d.induced = 1 :=
  (SegmentProductRankZero.zeroDatumLineEquiv d).finrank_eq.trans (Module.finrank_self ℂ)

/-- The actual segment product is nonzero, including when it has no blocks. -/
theorem segmentSocleProduct_nontrivial {n : ℕ} (d : SegmentProductDatum.{uV,uF} T n)
    (hd : d.HasSegmentSocles) : letI := T.topology; Nontrivial d.induced := by
  let _ := T.topology
  rcases Nat.eq_zero_or_pos d.length with hlen | hlen
  · have hn : n = 0 := by
      have hsum := d.degree_sum
      have : IsEmpty (Fin d.length) := hlen ▸ Fin.isEmpty'
      rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum
      exact hsum.symm
    subst n
    exact Module.nontrivial_of_finrank_eq_succ (empty_product_finrank T d)
  · apply ProductVanishing.nontrivial_normalizedProduct T d.shape d.blocks _ ⟨0, hlen⟩
    intro i
    obtain ⟨_, _, hi⟩ := hd i
    let := hi.1
    exact CuspidalSupport.nontrivial_of_isIrreducible (d.blocks i).representation

/-- Actual normalized induction of the irreducible segment blocks has finite length. -/
theorem segmentSocleProduct_isFiniteLength {n : ℕ} (hn : 0 < n)
    (d : SegmentProductDatum.{uV,uF} T n) (hd : d.HasSegmentSocles) :
    letI := T.topology
    IsFiniteLength (MonoidAlgebra ℂ (GeneralLinear n F.Carrier)) d.induced.representation.asModule := by
  let _ := T.topology
  apply irreducibleProductFiniteLength.{uF,max uF uV} F T n hn d.shape d.blocks
  intro i
  obtain ⟨_, _, hi⟩ := hd i
  exact hi.1

private theorem orderedSegmentProduct_stronglyIndecomposable
    (hHom : SegmentSocleProductHomogeneityStatement.{uF,uV} F T)
    (hProd : SegmentSocleProductHighestDerivativeStatement.{uF,uV} F T)
    (ψ : @HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier _ T.topology) :
    letI := T.topology
    ∀ (n : ℕ) (d : SegmentProductDatum.{uV,uF} T n),
      d.IsPrecedenceOrdered → d.HasSegmentSocles →
      IsStronglyIndecomposable d.induced.representation := by
  let _ := T.topology
  have hfree := cuspidalIntegralTwistFreeness.{uF,uV} T
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro d ho hd
    cases n with
    | zero =>
      let : d.induced.IsIrreducible :=
        Representation.isIrreducible_of_complex_finrank_eq_one _ (empty_product_finrank T d)
      intro S U hS hU
      rw [(eq_bot_or_eq_top S).resolve_left hS, (eq_bot_or_eq_top U).resolve_left hU]
      simpa only [inf_top_eq] using
        (top_ne_bot : (⊤ : Subrepresentation d.induced.representation) ≠ ⊥)
    | succ N =>
      let k := ∑ i, (d.segments i).rank
      have hk : k ≤ N + 1 := by
        calc
          k ≤ ∑ i, (d.segments i).degree := Finset.sum_le_sum fun i _ =>
            Nat.le_mul_of_pos_left _ (d.segments i).length_pos
          _ = N + 1 := d.degree_sum
      have hlen : 0 < d.length := by
        by_contra h
        have hl : d.length = 0 := by omega
        have hz : (∑ i, (d.segments i).degree) = 0 := by simp [hl]
        have := d.degree_sum
        omega
      have hkpos : 0 < k := by
        have : Nonempty (Fin d.length) := ⟨⟨0, hlen⟩⟩
        exact Finset.sum_pos (fun i _ => (d.segments i).rank_pos) Finset.univ_nonempty
      obtain ⟨hAbove, ⟨d', hlist, hs', ⟨e⟩⟩, _⟩ := hProd ψ (N + 1) d hd k hk rfl
      change List.ofFn d'.segments = (List.ofFn d.segments).filterMap SegmentContentShift.lower at hlist
      have ho' : d'.IsPrecedenceOrdered := by
        apply (isPrecedenceOrdered_iff_list d'.segments).mpr
        rw [hlist]
        exact precedenceOrderedList_filterMap_lower hfree (List.ofFn d.segments)
          ((isPrecedenceOrdered_iff_list d.segments).mp ho)
      have hSI' := ih (N + 1 - k) (by omega) d' ho' hs'
      have hSI := stronglyIndecomposable_of_iso.{uF,uV} e hSI'
      let R := (generalLinearRestriction T N).obj d.induced
      have hk' : 0 < k ∧ k ≤ N + 1 := ⟨hkpos, hk⟩
      have hD (j : ℕ) (hj : 0 < j ∧ j ≤ N + 1) :
          (generalLinearDerivative T ψ (N + 1) j hj.2).obj d.induced =
            (mirabolicDerivativeOfOrder T ψ N j hj).obj R := by
        cases j with
        | zero => exact (Nat.not_lt_zero _ hj.1).elim
        | succ j =>
          exact RestrictionBridge.generalLinearDerivative_succ_obj_eq T ψ hj.2 hj d.induced
      have hNonzero : Nontrivial ((mirabolicDerivativeOfOrder T ψ N k hk').obj R) := by
        rw [← hD k hk']
        exact (Langlands.Derivative.LevelCalculus.nontrivial_iff_of_iso e).mpr
          (segmentSocleProduct_nontrivial T d' hs')
      have hlevel : level T ψ R = k := by
        apply (level_eq_iff T ψ hkpos _).mpr
        refine ⟨hk, ⟨hk', hNonzero⟩, ?_⟩
        intro j hkj hj hnz
        have hj' : 0 < j ∧ j ≤ N + 1 := ⟨hkpos.trans hkj, hj⟩
        have hjNonzero := (hasNonzeroDerivative_iff T ψ hj' R).mp hnz
        rw [← hD j hj'] at hjNonzero
        let := hjNonzero
        exact not_subsingleton _ (hAbove j hj hkj)
      apply generalLinear_stronglyIndecomposable_of_highestDerivative T ψ N k hk' d.induced hlevel
        (hHom ψ N d hd (precedenceOrdered_endpointSeparated hfree d.segments ho))
      rwa [← hD k hk']

/-- The ordered product has a unique actual irreducible socle from endpoint
homogeneity and the highest derivative formula. -/
theorem orderedSegmentProductSocle_of_derivatives
    (hHom : SegmentSocleProductHomogeneityStatement.{uF,uV} F T)
    (hProd : SegmentSocleProductHighestDerivativeStatement.{uF,uV} F T) :
    OrderedSegmentProductSocleStatement.{uF,uV} F T := by
  let _ := T.topology
  intro n d ho hd
  cases n with
  | zero =>
    exact ⟨d.induced, ho, hd, irreducible_self_socle _
      (Representation.isIrreducible_of_complex_finrank_eq_one _ (empty_product_finrank T d))⟩
  | succ N =>
    let := T.valuativeRel
    let := T.localField
    obtain ⟨ψ⟩ := HarmonicAnalysis.nonempty_unitaryAdditiveCharacter F.Carrier
    have hSI := orderedSegmentProduct_stronglyIndecomposable T hHom hProd ψ (N + 1) d ho hd
    have hArt : IsArtinian (MonoidAlgebra ℂ (GeneralLinear (N + 1) F.Carrier))
        d.induced.representation.asModule :=
      (isFiniteLength_iff_isNoetherian_isArtinian.mp
        (segmentSocleProduct_isFiniteLength T (Nat.succ_pos N) d hd)).2
    obtain ⟨π, hπ⟩ := (strongIndecomposabilitySocle.{0,uF,0,max uF uV}).2.2.1
      (GeneralLinear (N + 1) F.Carrier) d.induced (segmentSocleProduct_nontrivial T d hd) hArt hSI
    exact ⟨π, ho, hd, hπ⟩

/-- The irreducible socle theorem for ordered segment products, including rank zero. -/
theorem orderedSegmentProductSocle (F : LocalFieldPackage.{uF}) (T : F.TopologicalData) :
    OrderedSegmentProductSocleStatement.{uF,uV} F T :=
  orderedSegmentProductSocle_of_derivatives T (segmentSocleProductHomogeneity F T)
    (segmentSocleProductHighestDerivative F T)

end Langlands.AllFieldBZ.Classification
