import Langlands.Representation.Classification.HeadTargetTransport
import Langlands.Representation.Classification.TwoFactorProductConstituentCommutativityProof
import Langlands.Representation.NormalizedIntertwining.HolomorphyFromRankOne
import Langlands.Representation.NormalizedIntertwining.LanglandsQuotientImageReduction
import Langlands.Representation.NormalizedIntertwining.RefinementHolomorphyDescent
import Langlands.Representation.NormalizedIntertwining.RefinementIntegralSquare
import Langlands.Representation.NormalizedIntertwining.SegmentReversalStages
import Langlands.Representation.NormalizedIntertwining.SpehBlockStageMaps
import Langlands.Representation.NormalizedIntertwining.SpehPairHolomorphyReduction

/-! # Rank-one reduction for the holomorphy of a Speh block exchange -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open Classification GeneralLinear HarmonicAnalysis MeasureTheory PadicField.TopologicalData
  RankinSelberg

universe uF uV

variable {p m : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  {n k : Fin m → ℕ}
  (δ : letI := F.canonicalTopologicalData.topology
    ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))

local notation "T" => F.canonicalTopologicalData
local notation "B" => segmentBlockShape n k
local notation "w" => (1 : Equiv.Perm (Fin (∑ i, (k i + 1))))
local notation "C" => reversedSegmentShape n k w
local notation "ξ" => reversedSegmentBlocks n k w δ
local notation "v" => reversedSegmentParameter n k w

private abbrev center (k : Fin m → ℕ) (i : Fin m) (a : Fin (k i + 1)) : ℂ :=
  (((k i : ℝ) / 2 - (a : ℕ) : ℝ) : ℂ)

private def CenteredSegmentRange (r k : ℕ)
    (ρ : letI := (T).topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (r + 1) F.Carrier))
    (J : letI := (T).topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((k + 1) * (r + 1)) F.Carrier)) : Prop :=
  ∃ A, IsNormalizedValue F ψ ν («B» := BlockShape.uniform (k + 1) (r + 1) r.succ_pos)
      Fin.revPerm (fun _ => ρ) (fun a => (((k : ℝ) / 2 - (a : ℕ) : ℝ) : ℂ)) A ∧
    letI := (T).topology
    Nonempty (A.range.toRepresentation.Equiv J.representation)

private abbrev CenteredSegmentDualQuotient
    (J : Blocks.{uF, max uF uV} T B) (i : Fin m) : Prop :=
  letI := (T).topology
  letI := (T).generalLinearTopologicalGroup ((B).size i)
  IsIrreducibleQuotient (centeredSegmentDatum n k F δ i).dual.centeredInduced.representation
    (J i).contragredient.representation

private abbrev ascendingSegmentInduction (i : Fin m) :=
  induced T (uniformSegmentRefinement n k i) (fun _ => δ i) (fun a => center k i a.rev)

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency.types false in
private theorem centeredSegmentDualQuotient_of_ascendingEmbedding
    (J : Blocks.{uF, max uF uV} T B) (i : Fin m)
    (hJ : (centeredSegmentDatum n k F δ i).IsSpeh (J i))
    (j : letI := (T).topology
      (J i).representation.IntertwiningMap (ascendingSegmentInduction δ i).representation)
    (hj : letI := (T).topology; Function.Injective j) :
    CenteredSegmentDualQuotient δ J i := by
  let := (T).topology
  let d := centeredSegmentDatum n k F δ i
  let := (T).generalLinearTopologicalGroup d.degree
  let S := uniformSegmentRefinement n k i
  let x : Fin (k i + 1) → ℝ := fun a => -d.exponent a
  let I := (T).twistedProductInduced S (fun _ => δ i) x
  have hx : (fun a => (x a : ℂ)) = fun a => center k i a.rev :=
    funext fun a => congrArg Complex.ofReal
      ((SpehDatum.exponent_rev F T d a).symm.trans (centeredSegmentDatum_exponent n k F δ i a.rev))
  have hI : I = ascendingSegmentInduction δ i :=
    (twistedProductInduced_eq_induced_real T S (fun _ => δ i) x).trans
      (congrArg (induced T S (fun _ => δ i)) hx)
  let HasEmbedding
      (X : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear d.degree F.Carrier)) : Prop :=
    ∃ j : (J i).representation.IntertwiningMap X.representation, Function.Injective j
  obtain ⟨j₀, hj₀⟩ := (congrArg HasEmbedding hI).mpr ⟨j, hj⟩
  obtain ⟨E⟩ := twistedProductOrdinaryDual.{uF, max uF uV} F T d.degree d.degree_pos S
    (fun _ => δ i) x (fun _ => hJ.1.2.2.isAdmissible)
  have hEq : (T).twistedProductInduced S (fun _ => d.dual.delta) (fun a => -x a) =
      d.dual.centeredInduced :=
    congrArg ((T).twistedProductInduced S (fun _ => d.dual.delta)) (funext fun _ => neg_neg _)
  let e := E.trans (SmoothRep.equivOfIso (CategoryTheory.eqToIso hEq))
  have hcof := compactOpen_cofinal F T d.degree
  have hAdm := TwoFactorCommutativity.isAdmissible_of_isIrreducible F T
    (J i).representation (J i).isSmooth hJ.2.1.1
  have hsurj := contragredientMap_surjective_of_injective_of_compact_cofinal hcof
    (J i).isSmooth I.isSmooth j₀ hj₀
  let := (T).generalLinearTopologicalGroup ((B).size i)
  exact ⟨((J i).isIrreducible_contragredient_iff hcof hAdm).mpr hJ.2.1.1,
    (contragredientMap j₀).comp e.symm.toIntertwiningMap, hsurj.comp e.symm.surjective⟩

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency.types true in
private theorem centeredSegmentInclusion_of_range
    (J : Blocks.{uF, max uF uV} T B) (i : Fin m)
    (hd : (centeredSegmentDatum n k F δ i).IsDiscreteSeries)
    (hRange : CenteredSegmentRange.{uF, uV} (ψ := ψ) (ν := ν) (n i) (k i) (δ i) (J i)) :
    (centeredSegmentDatum n k F δ i).IsSpeh (J i) ∧
      CenteredSegmentDualQuotient δ J i ∧
      ∃ j : CenteredSegmentInclusion n k δ J i, Function.Injective j := by
  let := F.canonicalTopologicalData.topology
  let d := centeredSegmentDatum n k F δ i
  let S := uniformSegmentRefinement n k i
  have hs : StrictAnti (fun c : Fin (k i + 1) => (center k i c).re) := by
    intro a b hab
    change (a : ℕ) < (b : ℕ) at hab
    simpa only [center, Complex.ofReal_re, sub_lt_sub_iff_left, Nat.cast_lt] using hab
  unfold CenteredSegmentRange at hRange
  obtain ⟨A, hA, ⟨e⟩⟩ := hRange
  have h := (strictLanglandsQuotientImage.{uF, uV} p F ψ ν _ S (fun _ => δ i)
    (fun _ => ⟨hd.1, hd.2.2.isAdmissible, hd.2⟩) (center k i) hs).2 A hA
  have hEq : d.centeredInduced = induced T S (fun _ => δ i) (center k i) := by
    have hreal : d.centeredInduced = induced T S (fun _ => δ i) (fun c => (d.exponent c : ℂ)) :=
      twistedProductInduced_eq_induced_real T S (fun _ => δ i) d.exponent
    have he : (fun c => (d.exponent c : ℂ)) = center k i :=
      funext fun c => congrArg Complex.ofReal (centeredSegmentDatum_exponent n k F δ i c)
    exact Eq.trans hreal (congrArg (induced T S (fun _ => δ i)) he)
  have hHead : IsIrreducibleHead d.centeredInduced.representation (J i).representation := by
    rw [hEq]
    exact IsIrreducibleHead.of_targetEquiv h e
  have hSpeh : d.IsSpeh (J i) := by
    apply d.isSpeh_of_isLanglandsHead hd
    change IsIrreducibleHead d.centeredInduced.representation (J i).representation
    exact hHead
  let E := segmentLocalReverseShapeEquiv.{uF, uV} T n k δ i (center k i)
  let I' := induced T (permutedShape S Fin.revPerm)
    (permutedBlocks («B» := S) Fin.revPerm (fun _ => δ i)) (permutedParameter Fin.revPerm (center k i))
  let inc : (J i).representation.IntertwiningMap I'.representation :=
    (Intertwining.subtypeIntertwiner A.range).comp e.symm.toIntertwiningMap
  let t : Fin (k i + 1) → ℂ := fun c => center k i c.rev
  let j : (J i).representation.IntertwiningMap (ascendingSegmentInduction δ i).representation :=
    E.toIntertwiningMap.comp inc
  have hj : Function.Injective j := by
    intro x y hxy
    exact e.symm.injective (Subtype.val_injective (E.injective hxy))
  let π : Blocks.{uF, max uF uV} T S := fun _ => δ i
  let X := twistedBlocks T S π t
  let Y := FiniteTensor.externalSmoothObject X
  have hModel : (induced T S π t).representation = (T).normalizedParabolicInduced S Y.representation :=
    ((T).normalizedProductInductionFunctor_obj S X).trans
      ((T).normalizedProductInduced_eq S (fun c => (X c).representation))
  refine ⟨hSpeh, centeredSegmentDualQuotient_of_ascendingEmbedding δ J i hSpeh j hj, ?_⟩
  let HasEmbedding := fun
      (ρ : Representation ℂ (GeneralLinear ((k i + 1) * (n i + 1)) F.Carrier)
        (induced T S π t : Type (max uF uV))) =>
    ∃ j : (J i).representation.IntertwiningMap ρ, Function.Injective j.toLinearMap
  have hEmbed : HasEmbedding ((T).normalizedParabolicInduced S Y.representation) :=
    (congrArg HasEmbedding hModel).mp ⟨j, hj⟩
  exact hEmbed

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency.types false in
private theorem normalizedHolomorphic_of_reversedSegmentExchanges
    (hd : ∀ i, (centeredSegmentDatum n k F δ i).IsDiscreteSeries)
    (σ : Equiv.Perm (Fin m)) (s : Fin m → ℂ)
    (hpair : ∀ (i l : Fin m), (i, l) ∈ permutationInversions m σ →
      ∀ (a : Fin (k i + 1)) (b : Fin (k l + 1)),
        IsNormalizedHolomorphicAt F ψ ν (Equiv.swap 0 1)
          (rankOneBlocks (n i).succ_pos (n l).succ_pos (δ i) (δ l))
          ![s i + center k i a, s l + center k l b]) :
    IsNormalizedHolomorphicAt F ψ ν (segmentBlockPermutation n k σ) ξ (v s) := by
  let := F.canonicalTopologicalData.topology
  let label (a : Fin (∑ i, (k i + 1))) := (segmentPosition k).symm ((segmentReversal k)⁻¹ a)
  have hlabel (i : Fin m) (a : Fin (k i + 1)) :
      label (segmentPosition k ⟨i, a⟩) = ⟨i, a.rev⟩ := by
    change (segmentPosition k).symm ((segmentReversal k)⁻¹ (segmentPosition k ⟨i, a⟩)) = _
    rw [segmentReversal_inv_segmentPosition, Equiv.symm_apply_apply]
  have hξ (a : Fin (C).length) :
      Representation.IsIrreducible (ξ a).representation ∧ (ξ a).IsAdmissible := by
    change Representation.IsIrreducible (δ (label a).1).representation ∧
      (δ (label a).1).IsAdmissible
    exact ⟨(hd _).1, (hd _).2.2.isAdmissible⟩
  refine normalizedHolomorphic_of_rankOneInversions.{uF, uV} («B» := C) ξ hξ
    (segmentBlockPermutation n k σ) (v s) ?_
  rintro ⟨a, b⟩ hab
  obtain ⟨⟨i, c⟩, rfl⟩ := (segmentPosition k).surjective a
  obtain ⟨⟨l, d⟩, rfl⟩ := (segmentPosition k).surjective b
  have hil := (mem_segmentBlockPermutation_inversions_iff n k σ i l c d).mp hab
  let a := segmentPosition k ⟨i, c⟩
  let b := segmentPosition k ⟨l, d⟩
  change IsNormalizedHolomorphicAt F ψ ν (Equiv.swap 0 1)
    (rankOneBlocks (n (label a).1).succ_pos (n (label b).1).succ_pos
      (δ (label a).1) (δ (label b).1)) ![v s a, v s b]
  have ha : v s a = s i + center k i c.rev :=
    (segmentParameter_reversed_apply n k w s i c).trans (add_comm _ _)
  have hb : v s b = s l + center k l d.rev :=
    (segmentParameter_reversed_apply n k w s l d).trans (add_comm _ _)
  rw [ha, hb, show label a = ⟨i, c.rev⟩ from hlabel i c,
    show label b = ⟨l, d.rev⟩ from hlabel l d]
  exact hpair i l hil c.rev d.rev

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency.types false in
private theorem normalizingFactors_eq_of_centeredSegmentQuotients
    (J : Blocks.{uF, max uF uV} T B)
    (hJ : ∀ i, (centeredSegmentDatum n k F δ i).IsSpeh (J i))
    (hDual : ∀ i, CenteredSegmentDualQuotient δ J i)
    (w' : Equiv.Perm (Fin (∑ i, (k i + 1))))
    (σ : Equiv.Perm (Fin m)) (s : Fin m → ℂ)
    (L : Fin m → Fin m → _root_.Polynomial ℂ) (ε : Fin m → Fin m → ℂˣ × ℤ)
    (Lf : Fin (∑ i, (k i + 1)) → Fin (∑ i, (k i + 1)) → _root_.Polynomial ℂ)
    (εf : Fin (∑ i, (k i + 1)) → Fin (∑ i, (k i + 1)) → ℂˣ × ℤ)
    (hL : IsInversionPairFactors F ψ ν σ J L ε)
    (hLf : IsInversionPairFactors F ψ ν (segmentBlockPermutation n k σ)
      (reversedSegmentBlocks n k w' δ) Lf εf) :
    normalizingNumerator T (segmentBlockPermutation n k σ) Lf
        (reversedSegmentParameter n k w' s) = normalizingNumerator T σ L s ∧
      normalizingDenominator T (segmentBlockPermutation n k σ) Lf εf
        (reversedSegmentParameter n k w' s) = normalizingDenominator T σ L ε s := by
  let := (T).topology
  let (r : ℕ) := (T).generalLinearTopologicalGroup r
  let d := centeredSegmentDatum n k F δ
  have hd i := (hJ i).1
  have hdDual i := (d i).dual_isDiscreteSeries (hd i)
  let label (a : Fin (∑ i, (k i + 1))) :=
    (segmentPosition k).symm ((w'⁻¹)⁻¹ (w'⁻¹ ((segmentReversal k)⁻¹ a)))
  have hlabel (i : Fin m) (a : Fin (k i + 1)) :
      label (segmentPosition k ⟨i, a⟩) = ⟨i, a.rev⟩ := by
    dsimp only [label]
    rw [inv_inv, segmentReversal_inv_segmentPosition]
    change (segmentPosition k).symm (w' (w'.symm _)) = _
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  have hfactor (i l : Fin m) (hil : (i, l) ∈ permutationInversions m σ)
      (a : Fin (k i + 1)) (b : Fin (k l + 1)) :
      let x := segmentPosition k ⟨i, a⟩
      let y := segmentPosition k ⟨l, b⟩
      IsPadicRankLPolynomial F ψ ν.val (δ i).representation (δ l).contragredient.representation
          (Lf x y) ∧
        IsPadicRankEpsilonFactor F ψ ν.val (δ i).representation (δ l).contragredient.representation
          (εf x y) := by
    intro x y
    have h := hLf (x, y) ((mem_segmentBlockPermutation_inversions_iff n k σ i l a b).mpr hil)
    change IsBlockPairLPolynomial.{uF, uV} F ψ ν (δ (label x).1)
        (δ (label y).1).contragredient (Lf x y) ∧
      IsBlockPairEpsilonFactor.{uF, uV} F ψ ν (δ (label x).1)
        (δ (label y).1).contragredient (εf x y) at h
    rw [show label x = ⟨i, a.rev⟩ from hlabel i a,
      show label y = ⟨l, b.rev⟩ from hlabel l b] at h
    exact ⟨h.1.toPadicRankLPolynomial F ψ ν (hd i).1 (hdDual l).1
        (hd i).2.2.isEssentiallySquareIntegrable (hdDual l).2.2.isEssentiallySquareIntegrable,
      h.2.toPadicRankEpsilonFactor F ψ ν (hd i).1 (hdDual l).1
        (hd i).2.2.isEssentiallySquareIntegrable (hdDual l).2.2.isEssentiallySquareIntegrable⟩
  let first (i : Fin m) := segmentPosition k ⟨i, (0 : Fin (k i + 1))⟩
  refine normalizingFactors_eq_of_segmentPairProducts n k σ T
    (fun i a => ((d i).exponent a : ℂ)) s (reversedSegmentParameter n k w' s) ?_
    L (fun i l => Lf (first i) (first l)) ε (fun i l => εf (first i) (first l)) Lf εf ?_ ?_ ?_
  · intro i a
    rw [centeredSegmentDatum_exponent]
    exact segmentParameter_reversed_apply n k w' s i a
  · intro il hil a b
    have hfirst := hfactor il.1 il.2 hil 0 0
    have hab := hfactor il.1 il.2 hil a b
    exact ⟨hab.1.unique hfirst.1, hab.2.unique hfirst.2⟩
  · intro il hil z
    exact (hL il hil).1.eval_eq_prod_of_centeredQuotients F ψ ν (hd il.1)
      (hdDual il.2) (hJ il.1).2.1 (hDual il.2) (hfactor il.1 il.2 hil 0 0).1 z
  · intro il hil z
    exact (hL il hil).2.monomial_eq_prod_of_centeredQuotients F ψ ν (hd il.1)
      (hdDual il.2) (hJ il.1).2.1 (hDual il.2) (hfactor il.1 il.2 hil 0 0).2 z

set_option maxHeartbeats 1750000 in
set_option maxRecDepth 2400 in
set_option backward.isDefEq.respectTransparency.types true in
private theorem normalizedHolomorphic_of_centeredSegmentRefinement
    (J : Blocks.{uF, max uF uV} T B)
    (hJ : ∀ i, (centeredSegmentDatum n k F δ i).IsSpeh (J i))
    (hDual : ∀ i, CenteredSegmentDualQuotient δ J i)
    (j : ∀ i, CenteredSegmentInclusion n k δ J i) (hj : ∀ i, Function.Injective (j i))
    (w' : Equiv.Perm (Fin (∑ i, (k i + 1))))
    (σ : Equiv.Perm (Fin m)) (s : Fin m → ℂ)
    (hFine : IsNormalizedHolomorphicAt F ψ ν (segmentBlockPermutation n k σ)
      (reversedSegmentBlocks n k w' δ) (reversedSegmentParameter n k w' s)) :
    IsNormalizedHolomorphicAt F ψ ν σ J s := by
  let := F.canonicalTopologicalData.topology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  let C' := reversedSegmentShape n k w'
  let ξ' := reversedSegmentBlocks n k w' δ
  let v' := reversedSegmentParameter n k w'
  let τ := segmentBlockPermutation n k σ
  let S := uniformSegmentRefinement n k
  let pos := segmentPosition k
  let hsize := reversedSegmentShape_size n k w'
  let hindex := reversedSegmentShape_index n k w'
  let f₀ := fixedReversedSegmentStageMapsOf n k w' δ j hj
  choose f hf hL using exists_reversedSegmentStageMaps n k w' δ f₀.1 f₀.2
  let L : BlockTensor T B J →ₗ[ℂ] BlockTensor T C' ξ' :=
    fixedRefinementCoefficientMap T C' B S pos hsize f₀.1
  have hperm := reversedSegmentShape_blockPermutation n k w' σ
  have hCoeff : ∀ t z, @refinementCoefficientMap.{uF, max uF uV} p _ F
      T _ C' B S pos hsize J ξ' t (v' t) (f t) z = L z := by
    intro t z
    change Fin m → ℂ at t
    have ht := hL t z
    dsimp only [C', S, pos, hsize, ξ', v', L]
    with_reducible exact ht
  let μ : AdditiveHaarMeasure F.Carrier := ν.val
  have hSquare := @orderedRefinementInducedIntegralSquare.{uF, max uF uV} p _ F
    T _ C' B S pos hsize hindex σ τ hperm J ξ' v' f hf L hCoeff μ
  have hu : v' = affineExponents (fun a : Fin C'.length => (pos.symm a).1) (v' 0) := by
    funext t
    exact (reversedSegmentParameter_eq_add n k w' t).trans (funext fun a => add_comm _ _)
  have hAdm (i : Fin m) : Representation.IsIrreducible (J i).representation ∧
      (J i).IsAdmissible := by
    have hirr := (hJ i).2.1.1
    exact ⟨hirr, TwoFactorCommutativity.isAdmissible_of_isIrreducible F T
      (J i).representation (J i).isSmooth hirr⟩
  refine normalizedHolomorphic_of_affineRefinement.{uF, uV} («B» := B) («C» := C')
    (σ := σ) (τ := τ) (π := J) (ρ := ξ') (u := v') _ _ hu hAdm
    _ _ _ _ hSquare.2.2.1 hSquare.2.1 hSquare.2.2.2.1
    (exists_convergenceChamber_segmentBlockPermutation n k σ w') hSquare.2.2.2.2 ?_ hFine
  intro Lc ec Lf ef hLc hLf t
  exact normalizingFactors_eq_of_centeredSegmentQuotients δ J hJ hDual w' σ t Lc ec Lf ef hLc hLf

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency.types true in
/-- Holomorphy of a Speh block exchange follows from the constituent exchanges. -/
theorem spehPairRankOneHolomorphy :
    SpehPairRankOneHolomorphyStatement.{uF, uV} := by
  intro p hp F ψ ν r r' hr hr' δ δ' hd hd' k k' J hA hA' π hπ hπ' s S σ hExchanges
  let T' := F.canonicalTopologicalData
  let := T'.topology
  obtain _ | r := r
  · omega
  obtain _ | r' := r'
  · omega
  have hπeq : π = rankOneBlocks hr hr' δ δ' := by
    funext a
    fin_cases a
    · exact hπ
    · exact hπ'
  subst π
  let ranks : Fin 2 → ℕ := ![r, r']
  let lengths : Fin 2 → ℕ := ![k, k']
  let Δ : ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (ranks i + 1) F.Carrier) := by
    refine Fin.cases δ ?_
    intro a
    have ha : a = 0 := Subsingleton.elim _ _
    subst a
    exact δ'
  let J₀ : Blocks.{uF, max uF uV} T' (segmentBlockShape ranks lengths) := by
    refine Fin.cases (J 0) ?_
    intro a
    have ha : a = 0 := Subsingleton.elim _ _
    subst a
    exact J 1
  change CenteredSegmentRange.{uF, uV} (ψ := ψ) (ν := ν) r k δ (J 0) at hA
  change CenteredSegmentRange.{uF, uV} (ψ := ψ) (ν := ν) r' k' δ' (J 1) at hA'
  have hBlock (i : Fin 2) : (centeredSegmentDatum ranks lengths F Δ i).IsSpeh (J₀ i) ∧
      CenteredSegmentDualQuotient Δ J₀ i ∧
      ∃ j : CenteredSegmentInclusion ranks lengths Δ J₀ i, Function.Injective j := by
    fin_cases i
    · exact centeredSegmentInclusion_of_range.{uF, uV} (ψ := ψ) (ν := ν)
        (n := ranks) (k := lengths) Δ J₀ 0 hd hA
    · exact centeredSegmentInclusion_of_range.{uF, uV} (ψ := ψ) (ν := ν)
        (n := ranks) (k := lengths) Δ J₀ 1 hd' hA'
  choose j hj using fun i => (hBlock i).2.2
  have hFine := normalizedHolomorphic_of_reversedSegmentExchanges (ψ := ψ) (ν := ν)
    (k := lengths) Δ (fun i => (hBlock i).1.1) σ s (by
      intro i l hil
      have hlt := ((mem_permutationInversions_iff 2 σ (i, l)).mp hil).1
      change i < l at hlt
      have hi : i = 0 := by omega
      have hl : l = 1 := by omega
      subst i
      subst l
      exact hExchanges)
  have hCoarse := normalizedHolomorphic_of_centeredSegmentRefinement Δ J₀
    (fun i => (hBlock i).1) (fun i => (hBlock i).2.1) j hj 1 σ s hFine
  have hRank : (∑ i, (lengths i + 1) * (ranks i + 1)) =
      (k + 1) * (r + 1) + (k' + 1) * (r' + 1) := Fin.sum_univ_two _
  exact (holomorphic_iff_of_block_data_eq (ψ := ψ) (ν := ν)
    («B» := segmentBlockShape ranks lengths) (D := S) hRank rfl
    (π := J₀) (ρ := J) (σ := σ) (τ := σ) (s := s) (t := s)
    (fun a => by fin_cases a <;> rfl) (fun a => by fin_cases a <;> rfl)
    (fun _ => rfl) (fun _ => rfl)).mp hCoarse

end Langlands.NormalizedIntertwining
