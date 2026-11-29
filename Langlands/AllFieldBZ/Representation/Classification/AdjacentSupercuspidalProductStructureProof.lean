import Langlands.AllFieldBZ.Representation.Classification.AdjacentSupercuspidalProductStructureStatement
import Langlands.AllFieldBZ.Representation.Classification.AdjacentSupercuspidalProductReducibilityProof
import Langlands.AllFieldBZ.Representation.Classification.TwoSupercuspidalBinaryProductBridge
import Langlands.AllFieldBZ.Representation.CuspidalSupport.InducedJacquetCount
import Langlands.AllFieldBZ.Representation.CuspidalSupport.CuspidalTensorProof
import Langlands.AllFieldBZ.Representation.CuspidalSupport.AssociatedProof
import Langlands.AllFieldBZ.Representation.CuspidalSupport.InducedJacquetEvaluation
import Langlands.AllFieldBZ.Representation.CuspidalSupport.MinimalJacquetProof
import Langlands.AllFieldBZ.Representation.CuspidalSupport.NonassociatedJacquetSubquotientsProof
import Langlands.AllFieldBZ.Representation.CuspidalSupport.TotalConjugatingCountProof
import Langlands.AllFieldBZ.Representation.Derivative.OrderedCuspidalProductTwistOne
import Langlands.Representation.Classification.TwoSupercuspidalAdjacentStructure
import Langlands.Representation.Exponents.WeylBranchPiecesSubquotient
import Langlands.Representation.Smooth.IrreducibleRealization
import Langlands.Representation.Tensor.ExternalSubquotient

/-! Length and normalized Jacquet modules at an adjacent pair. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

namespace Langlands.AllFieldBZ.Classification.TwoSupercuspidalAdjacent

open Langlands.GeneralLinear Langlands.Geometric
open Langlands.CuspidalSupport (ConjugatesLevi LevisAssociated MinimalConjugatingPermutations
  IsLeviQuasicuspidal IsLeviCuspidal transport blockMap)
open Langlands.CuspidalSupport.JacquetLength (isIrreducible_of_equiv)
open Langlands.AllFieldBZ.CuspidalSupport
open Langlands.AllFieldBZ.CuspidalSupport.JacquetLength
open Langlands.AllFieldBZ.LocalFieldPackage.TopologicalData
open Langlands.Classification.TwoSupercuspidalAdjacent (eq_of_levisAssociated fin_two_eq_of_ne
  eq_of_blockMap_zero_eq fixEquiv swapEquiv eq_one_of_one_add_eq_two twoStep_pieces_of_exact
  second_factor_of_series hasCompositionSeriesLength_two inf_eq_bot_and_sup_eq_top
  nonempty_equiv_quotient_of_compl nonempty_equiv_quotientRep_bot nonempty_equiv_quotientRep_top
  subrepresentationEquiv)

universe uF uV

section Adjacent

variable (F : LocalFieldPackage.{uF}) (T : F.TopologicalData)
  {k : ℕ} (hk : 0 < k)

/-- The supercuspidal factors `(ρ, ρ')` of the two blocks. -/
def twoBlockCuspidal
    (ρ ρ' : letI := T.topology; SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := k)) :
    letI := T.topology
    ∀ i : Fin (Shahidi.twoBlocks k k hk hk).length,
      SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := (Shahidi.twoBlocks k k hk hk).size i) :=
  Fin.cases ρ (Fin.cases ρ' finZeroElim)

theorem twoBlockCuspidal_obj
    (ρ ρ' : letI := T.topology; SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := k)) :
    letI := T.topology
    (fun i => (twoBlockCuspidal F T hk ρ ρ' i).obj) =
      Langlands.Classification.twoBlockFactors hk hk ρ.obj ρ'.obj := by
  let := T.topology
  funext i
  rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i with hi | hi <;> subst hi <;> rfl

/-- The external tensor product `ρ ⊗ ρ'` is irreducible and cuspidal. -/
theorem tensor_irreducible_cuspidal
    (ρ ρ' : letI := T.topology; SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := k)) :
    letI := T.topology
    (FiniteTensor.externalSmoothObject
        (Langlands.Classification.twoBlockFactors hk hk ρ.obj ρ'.obj)).IsIrreducible ∧
      IsLeviCuspidal (Shahidi.twoBlocks k k hk hk)
        (FiniteTensor.externalSmoothObject
          (Langlands.Classification.twoBlockFactors hk hk ρ.obj ρ'.obj)).representation := by
  let := T.topology
  rw [← twoBlockCuspidal_obj F T hk ρ ρ']
  exact glCuspidalTensor.{uV, uF} F T (k + k) (by omega) _ (twoBlockCuspidal F T hk ρ ρ')

private theorem isEmpty_equiv_swap
    (ρ ρ' : letI := T.topology; SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := k))
    (h : letI := T.topology
      ρ'.isoClass = T.supercuspidalClassRealPowerTwist k 1 ρ.isoClass ∨
        ρ.isoClass = T.supercuspidalClassRealPowerTwist k 1 ρ'.isoClass) :
    letI := T.topology
    IsEmpty ((FiniteTensor.externalSmoothObject
        (Langlands.Classification.twoBlockFactors hk hk ρ.obj ρ'.obj)).representation.Equiv
      (FiniteTensor.externalSmoothObject
        (Langlands.Classification.twoBlockFactors hk hk ρ'.obj ρ.obj)).representation) := by
  let := T.topology
  refine ⟨fun e => ?_⟩
  let A := Langlands.Classification.twoBlockFactors hk hk ρ.obj ρ'.obj
  let B := Langlands.Classification.twoBlockFactors hk hk ρ'.obj ρ.obj
  have hB (i : Fin 2) : (B i).representation.IsIrreducible := by
    fin_cases i
    · exact ρ'.property.1
    · exact ρ.property.1
  have hsub : WeylBranchPieces.IsSubquotient
      (FiniteTensor.external (fun i => (A i).representation))
      (FiniteTensor.external (fun i => (B i).representation)) :=
    WeylBranchPieces.IsSubquotient.of_equiv e
  have h0 := FiniteTensor.isSubquotient_factor_of_external
    (fun i => (A i).representation) (fun i => (B i).representation) hB hsub (0 : Fin 2)
  obtain ⟨E⟩ := Langlands.CuspidalInductionJacquetConstituent.nonempty_equiv_of_isSubquotient
    (A := ρ.obj.representation) (Y := ρ'.obj.representation) ρ.property.1 ρ'.property.1 h0
  have twist_contradiction (X Y : SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := k))
      (hXY : X.obj.representation.Equiv Y.obj.representation)
      (hY : Y.isoClass = T.supercuspidalClassRealPowerTwist k 1 X.isoClass) : False := by
    let X' := SupercuspidalRep.twist (T.determinantPowerCharacter k 1)
      (T.isOpen_ker_determinantPowerCharacter k 1)
      (T.ker_determinant_le_ker_determinantPowerCharacter k 1) X
    change Y.isoClass = X'.isoClass at hY
    obtain ⟨f⟩ := (SupercuspidalRep.isoClass_eq_iff Y X').mp hY
    let f' := SmoothRep.equivOfIso ((supercuspidalProperty (F := F.Carrier) (n := k)).ι.mapIso f)
    exact one_ne_zero (Derivative.OrderedCuspidalProductTwistOne.exponent_eq_zero T k hk
      X.obj X.property.2.1 X.property.1 1 (hXY.trans f'))
  exact h.elim (twist_contradiction ρ ρ' E) (twist_contradiction ρ' ρ E.symm)

end Adjacent

private theorem normalizedJacquetEquiv_of_inclusion {F : LocalFieldPackage.{uF}}
    (T : F.TopologicalData) {n : ℕ} (C : BlockShape n)
    {V : Type (max uF uV)} {W : Type uV}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (A : Representation ℂ (GeneralLinear n F.Carrier) V)
    (B : Representation ℂ (C.Levi F.Carrier) W)
    (j : A.IntertwiningMap (T.normalizedParabolicInduced C B)) (hj : j ≠ 0)
    (hA : (T.normalizedJacquet C A).IsIrreducible) (hB : B.IsIrreducible) :
    Nonempty ((T.normalizedJacquet C A).Equiv B) := by
  obtain ⟨f, hf⟩ := exists_ne_zero_normalizedJacquet_hom.{uF, max uF uV, uV} T C
    (X := A) (σ := B) j hj
  exact ⟨f.ofBijective ((Representation.IsIrreducible.bijective_or_eq_zero f).resolve_right hf)⟩

section Structure

variable (F : LocalFieldPackage.{uF}) (T : F.TopologicalData)
  {k : ℕ} (hk : 0 < k)

set_option hygiene false in
local notation "𝔅" => Shahidi.twoBlocks k k hk hk

/-- There are exactly two minimal permutations conjugating the `(k, k)` Levi
onto itself. -/
theorem card_minimalConjugating :
    Nat.card (MinimalConjugatingPermutations (F := F.Carrier) 𝔅 𝔅) = 2 := by
  have := Fintype.ofFinite (BlockShape (k + k))
  obtain ⟨_, hcard⟩ := totalConjugatingCount F (k + k) 𝔅
  rw [Nat.card_sigma, Finset.sum_eq_single 𝔅] at hcard
  · exact hcard
  · intro C _ hC
    have : IsEmpty (MinimalConjugatingPermutations (F := F.Carrier) 𝔅 C) :=
      ⟨fun w => hC (eq_of_levisAssociated hk ⟨⟨w.val.val, w.property⟩⟩)⟩
    exact Nat.card_of_isEmpty
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem levisAssociated_self : LevisAssociated (F := F.Carrier) 𝔅 𝔅 := by
  obtain ⟨⟨w⟩, -⟩ := Nat.card_pos_iff.1 (by rw [card_minimalConjugating F hk]; omega :
    0 < Nat.card (MinimalConjugatingPermutations (F := F.Carrier) 𝔅 𝔅))
  exact ⟨⟨w.val.val, w.property⟩⟩

set_option maxHeartbeats 6000000 in
/-- The algebraic core of Ze80 1.11(b). Let `σ` be irreducible quasicuspidal on
the `(k, k)` Levi, not equivalent to `σ'`, and let its transport along the
block-swapping minimal permutation be equivalent to `σ'`. Then the normalized
`(k, k)` Jacquet module of `π = i(σ)` has length two and `π` is nonzero. Every
invariant subspace `S` other than zero and `π` covers zero and is covered by
`π`. The Jacquet module of `S` is equivalent to `σ`, and that of `π / S` to
`σ'`. -/
theorem properStructure
    (hnon : NonassociatedJacquetSubquotientsTheorem.{uF, uV} F T (k + k))
    (hfilt : AssociatedJacquetFiltrationTheorem.{uF, uV} F T (k + k))
    (σ σ' : letI := T.topology; SmoothRep.{0, uF, uV} ℂ ((𝔅).Levi F.Carrier))
    (hσ : letI := T.topology; σ.IsIrreducible)
    (hσq : letI := T.topology; IsLeviQuasicuspidal 𝔅 σ.representation)
    (hswap : letI := T.topology; IsEmpty (σ.representation.Equiv σ'.representation))
    (hw : letI := T.topology; ∀ w : MinimalConjugatingPermutations (F := F.Carrier) 𝔅 𝔅,
      blockMap 𝔅 𝔅 w.val.val 0 = 1 →
      Nonempty ((transport _ _ w.val.val w.property σ.representation).Equiv
        σ'.representation)) :
    letI := T.topology
    jacquetLength T {𝔅} (T.normalizedParabolicInduced 𝔅 σ.representation) = 2 ∧
    (⊥ : Subrepresentation (T.normalizedParabolicInduced 𝔅 σ.representation)) ≠ ⊤ ∧
    ∀ S : Subrepresentation (T.normalizedParabolicInduced 𝔅 σ.representation),
      S ≠ ⊥ → S ≠ ⊤ →
      (⊥ ⋖ S ∧ S ⋖ ⊤) ∧
      Nonempty ((T.normalizedJacquet 𝔅 S.toRepresentation).Equiv σ.representation) ∧
      Nonempty ((T.normalizedJacquet 𝔅
        ((T.normalizedParabolicInduced 𝔅 σ.representation).quotient S.toSubmodule
          (fun g _ hv => S.apply_mem_toSubmodule g hv))).Equiv σ'.representation) := by
  let := T.topology
  have hI1 : ∀ C, LevisAssociated (F := F.Carrier) 𝔅 C →
      C ∈ ({𝔅} : Finset (BlockShape (k + k))) :=
    fun C hC => Finset.mem_singleton.2 (eq_of_levisAssociated hk hC)
  have hπ : IsSmooth (T.normalizedParabolicInduced 𝔅 σ.representation) :=
    T.isSmooth_normalizedParabolicInduced _ σ.representation
  have hf := (hfilt 𝔅 𝔅 σ hσq (levisAssociated_self F hk)).2
  obtain ⟨r, e, s, hs⟩ := hf
  have hsimple : s.HasSimpleFactors := fun i => by
    obtain ⟨φ⟩ := hs i
    exact isIrreducible_of_equiv φ.symm
      (isIrreducible_transport _ (e i).property hσ)
  have hr : r = 2 := by
    have := card_minimalConjugating F hk
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin] at this
    exact this
  subst hr
  have hlen : jacquetLength T {𝔅} (T.normalizedParabolicInduced 𝔅 σ.representation) = 2 := by
    rw [jacquetLength, Finset.sum_singleton]
    have := repLength_eq_of_hasSimpleFactors s hsimple
    rw [Nat.cast_ofNat] at this
    exact this
  have hfin : jacquetLength T {𝔅} (T.normalizedParabolicInduced 𝔅 σ.representation) ≠ ⊤ := by
    rw [hlen]; simp
  have hμ := count_strictMono T {𝔅} hπ hfin
    (one_le_jacquetLength_stepQuotient T minimalNonzeroJacquet.{uF, max uF uV} hnon _ _ hI1
      σ hσq)
  have hμ0 : count T {𝔅} (⊥ : Subrepresentation
      (T.normalizedParabolicInduced 𝔅 σ.representation)) = 0 := count_bot T _
  have hμ2 : count T {𝔅} (⊤ : Subrepresentation
      (T.normalizedParabolicInduced 𝔅 σ.representation)) = 2 := by
    rw [count_top, hlen]; rfl
  have hne : (⊥ : Subrepresentation (T.normalizedParabolicInduced 𝔅 σ.representation)) ≠ ⊤ :=
    fun h => absurd (hμ0.symm.trans ((congrArg (count T {𝔅}) h).trans hμ2)) (by decide)
  refine ⟨hlen, hne, fun S hS0 hS1 => ?_⟩
  have h1 := hμ (bot_lt_iff_ne_bot.2 hS0)
  have h2 := hμ (lt_top_iff_ne_top.2 hS1)
  have hS : count T {𝔅} S = 1 := by omega
  have hcov : ⊥ ⋖ S ∧ S ⋖ ⊤ :=
    ⟨LengthTwo.covBy_of_count hμ (bot_lt_iff_ne_bot.2 hS0) (by omega),
      LengthTwo.covBy_of_count hμ (lt_top_iff_ne_top.2 hS1) (by omega)⟩
  -- the short exact sequence `S → π → π / S`
  let incl : S.toRepresentation.IntertwiningMap
      (T.normalizedParabolicInduced 𝔅 σ.representation) := subtypeMap S
  let q : (T.normalizedParabolicInduced 𝔅 σ.representation).IntertwiningMap
      ((T.normalizedParabolicInduced 𝔅 σ.representation).quotient S.toSubmodule
        (fun g _ hv => S.apply_mem_toSubmodule g hv)) :=
    { toLinearMap := S.toSubmodule.mkQ
      isIntertwining' := fun _ => rfl }
  have hex : LinearMap.range incl.toLinearMap = LinearMap.ker q.toLinearMap := by
    change LinearMap.range S.toSubmodule.subtype = LinearMap.ker S.toSubmodule.mkQ
    rw [Submodule.range_subtype, Submodule.ker_mkQ]
  have hsplit := jacquetLength_eq_add_of_exact T {𝔅} incl q hπ (subtypeMap_injective S)
    (Submodule.mkQ_surjective _) hex
  have hlenS : jacquetLength T {𝔅} S.toRepresentation = 1 := by
    have hne : jacquetLength T {𝔅} S.toRepresentation ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (jacquetLength_le T {𝔅} hπ S)
    rw [← ENat.natCast_toNat hne]
    change ((count T {𝔅} S : ℕ) : ℕ∞) = 1
    rw [hS]; rfl
  have hlenQ : jacquetLength T {𝔅}
      ((T.normalizedParabolicInduced 𝔅 σ.representation).quotient S.toSubmodule
        (fun g _ hv => S.apply_mem_toSubmodule g hv)) = 1 :=
    eq_one_of_one_add_eq_two ((congrArg (· + _) hlenS.symm).trans (hsplit.symm.trans hlen))
  have hirrS : (T.normalizedJacquet 𝔅 S.toRepresentation).IsIrreducible := by
    rw [← repLength_eq_one_iff]
    rw [jacquetLength, Finset.sum_singleton] at hlenS
    exact hlenS
  have hirrQ : (T.normalizedJacquet 𝔅
      ((T.normalizedParabolicInduced 𝔅 σ.representation).quotient S.toSubmodule
        (fun g _ hv => S.apply_mem_toSubmodule g hv))).IsIrreducible := by
    rw [← repLength_eq_one_iff]
    rw [jacquetLength, Finset.sum_singleton] at hlenQ
    exact hlenQ
  -- Frobenius reciprocity identifies the Jacquet module of `S`
  have eS : Nonempty ((T.normalizedJacquet 𝔅 S.toRepresentation).Equiv σ.representation) := by
    have hincl : incl ≠ 0 := by
      intro h
      apply hS0
      refine eq_bot_iff.2 fun v hv => ?_
      have hv0 := congrArg (fun f => f ⟨v, hv⟩) h
      exact (LengthTwo.mem_bot_iff v).2 hv0
    exact normalizedJacquetEquiv_of_inclusion.{uF, uV} T 𝔅 S.toRepresentation
      σ.representation incl hincl hirrS hσ
  refine ⟨hcov, eS, ?_⟩
  -- the image of `r(S)` in `r(π)` is the first step of a composition series
  have hJ := T.normalizedJacquetMap_exact 𝔅 incl q hπ (subtypeMap_injective S)
    (Submodule.mkQ_surjective _) hex
  obtain ⟨hinj, hrex, hsurj⟩ := hJ
  have hP := twoStep_pieces_of_exact _ _ hinj hsurj hrex
  obtain ⟨⟨ψ0⟩, ⟨ψ1⟩⟩ := hP
  obtain ⟨eS'⟩ := eS
  have ht : (LengthTwo.twoStep (T.normalizedJacquetMap 𝔅 incl).range).HasSimpleFactors := by
    intro i
    fin_cases i
    · exact isIrreducible_of_equiv (ψ0.trans eS').symm hσ
    · exact isIrreducible_of_equiv ψ1.symm hirrQ
  -- The block permutation distinguishes the two factors of the geometric filtration.
  have hpieces : ∀ i, Nonempty ((s.gradedRepresentation i).ρ.Equiv σ.representation) ∨
      Nonempty ((s.gradedRepresentation i).ρ.Equiv σ'.representation) := by
    intro i
    obtain ⟨χ⟩ := hs i
    rcases (show ∀ a : Fin 2, a = 0 ∨ a = 1 by decide) (blockMap 𝔅 𝔅 (e i).val.val 0) with h | h
    · exact Or.inl ⟨χ.trans (fixEquiv hk (e i) h σ.representation)⟩
    · obtain ⟨ω⟩ := hw (e i) h
      exact Or.inr ⟨χ.trans ω⟩
  have hfix : ∀ i, Nonempty ((s.gradedRepresentation i).ρ.Equiv σ.representation) →
      blockMap 𝔅 𝔅 (e i).val.val 0 = 0 := by
    intro i hi
    obtain ⟨φ⟩ := hi
    by_contra hne
    have h1 : blockMap 𝔅 𝔅 (e i).val.val 0 = 1 :=
      fin_two_eq_of_ne (a := 0) (Ne.symm hne) (show (0 : Fin 2) ≠ 1 by decide)
    obtain ⟨χ⟩ := hs i
    obtain ⟨ω⟩ := hw _ h1
    exact hswap.false (φ.symm.trans (χ.trans ω))
  have hnot : ¬ (Nonempty ((s.gradedRepresentation 0).ρ.Equiv σ.representation) ∧
      Nonempty ((s.gradedRepresentation 1).ρ.Equiv σ.representation)) := by
    rintro ⟨h0, h1⟩
    have h01 := e.injective (eq_of_blockMap_zero_eq hk ((hfix 0 h0).trans (hfix 1 h1).symm))
    exact absurd h01 (by decide)
  have hY := second_factor_of_series s
    (LengthTwo.twoStep (T.normalizedJacquetMap 𝔅 incl).range) hsimple ht hpieces hnot
    ⟨ψ0.trans eS'⟩
  obtain ⟨φ⟩ := hY
  exact ⟨ψ1.symm.trans φ⟩

end Structure

section Assembly

variable (F : LocalFieldPackage.{uF}) (T : F.TopologicalData)
  {k : ℕ} (hk : 0 < k)

set_option hygiene false in
local notation "𝔅" => Shahidi.twoBlocks k k hk hk

/-- Ze80 1.11(b) for one adjacent pair `ρ' ≅ νρ` or `ρ ≅ νρ'`, given the
associated Jacquet filtration and the nonassociated subquotient theorem at rank
`2k`. Every nonzero proper invariant subspace of `ρ × ρ'` has Jacquet module
`ρ ⊗ ρ'` and quotient Jacquet module `ρ' ⊗ ρ`. If `ρ × ρ'` is reducible, it
has length two and exactly one such subspace, and both the subspace and the
quotient are irreducible. -/
theorem adjacentStructure
    (hnon : NonassociatedJacquetSubquotientsTheorem.{uF, uV} F T (k + k))
    (hfilt : AssociatedJacquetFiltrationTheorem.{uF, uV} F T (k + k))
    (ρ ρ' : letI := T.topology; SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := k))
    (h : letI := T.topology
      ρ'.isoClass = T.supercuspidalClassRealPowerTwist k 1 ρ.isoClass ∨
        ρ.isoClass = T.supercuspidalClassRealPowerTwist k 1 ρ'.isoClass) :
    letI := T.topology
    let P := (T.normalizedProductInductionFunctor 𝔅).obj
      (Langlands.Classification.twoBlockFactors hk hk ρ.obj ρ'.obj)
    (¬ P.IsIrreducible →
      HasCompositionSeriesLength P.obj 2 ∧
        (∃! S : Subrepresentation P.representation, S ≠ ⊥ ∧ S ≠ ⊤) ∧
        ∀ S : Subrepresentation P.representation, S ≠ ⊥ → S ≠ ⊤ →
          (SmoothRep.subrepresentation P S).IsIrreducible ∧
            (SmoothRep.quotient P S).IsIrreducible) ∧
    ∀ S : Subrepresentation P.representation, S ≠ ⊥ → S ≠ ⊤ →
      Nonempty (((T.normalizedJacquetFunctor 𝔅).obj
          (SmoothRep.subrepresentation P S)).representation.Equiv
        (FiniteTensor.externalSmoothObject
          (Langlands.Classification.twoBlockFactors hk hk ρ.obj ρ'.obj)).representation) ∧
      Nonempty (((T.normalizedJacquetFunctor 𝔅).obj
          (SmoothRep.quotient P S)).representation.Equiv
        (FiniteTensor.externalSmoothObject
          (Langlands.Classification.twoBlockFactors hk hk ρ'.obj ρ.obj)).representation) := by
  let := T.topology
  intro P
  have hσ := tensor_irreducible_cuspidal F T hk ρ ρ'
  have hsw := isEmpty_equiv_swap F T hk ρ ρ' h
  have hPS := properStructure F T hk hnon hfilt
    (FiniteTensor.externalSmoothObject (Langlands.Classification.twoBlockFactors hk hk ρ.obj ρ'.obj))
    (FiniteTensor.externalSmoothObject (Langlands.Classification.twoBlockFactors hk hk ρ'.obj ρ.obj))
    hσ.1 hσ.2.2 hsw (fun w hw => ⟨swapEquiv hk w ρ.obj ρ'.obj hw⟩)
  obtain ⟨-, hne, hS⟩ := hPS
  have hne' : (⊥ : Subrepresentation P.representation) ≠ ⊤ := hne
  have hall : ∀ S : Subrepresentation P.representation, S ≠ ⊥ → S ≠ ⊤ →
      (⊥ ⋖ S ∧ S ⋖ ⊤) ∧
      Nonempty ((T.normalizedJacquet 𝔅 S.toRepresentation).Equiv
        (FiniteTensor.externalSmoothObject
          (Langlands.Classification.twoBlockFactors hk hk ρ.obj ρ'.obj)).representation) ∧
      Nonempty ((T.normalizedJacquet 𝔅
        (P.representation.quotient S.toSubmodule
          (fun g _ hv => S.apply_mem_toSubmodule g hv))).Equiv
        (FiniteTensor.externalSmoothObject
          (Langlands.Classification.twoBlockFactors hk hk ρ'.obj ρ.obj)).representation) := hS
  refine ⟨fun hred => ?_, fun S h₀ h₁ => ?_⟩
  · have hex : ∃ S : Subrepresentation P.representation, S ≠ ⊥ ∧ S ≠ ⊤ := by
      by_contra hno
      exact hred
        { toNontrivial := ⟨⟨⊥, ⊤, hne'⟩⟩
          eq_bot_or_eq_top := fun S => (em (S = ⊥)).imp id
            (fun h₀ => by_contra fun h₁ => hno ⟨S, h₀, h₁⟩) }
    obtain ⟨S, hS₀, hS₁⟩ := hex
    obtain ⟨⟨c₁, c₂⟩, -, ⟨eQ⟩⟩ := hall S hS₀ hS₁
    refine ⟨hasCompositionSeriesLength_two S c₁ c₂, ⟨S, ⟨hS₀, hS₁⟩, fun S' hT => ?_⟩,
      fun S' h₀ h₁ => ?_⟩
    · by_contra hST
      obtain ⟨⟨d₁, d₂⟩, ⟨eT⟩, -⟩ := hall S' hT.1 hT.2
      obtain ⟨hi, hs⟩ := inf_eq_bot_and_sup_eq_top c₁ c₂ d₁ d₂ (Ne.symm hST)
      obtain ⟨φ⟩ := nonempty_equiv_quotient_of_compl P.representation hi hs
      exact hsw.false (eT.symm.trans ((normalizedJacquetEquiv T 𝔅 φ).trans eQ))
    · obtain ⟨⟨d₁, d₂⟩, -, -⟩ := hall S' h₀ h₁
      constructor
      · obtain ⟨φ⟩ := nonempty_equiv_quotientRep_bot P.representation S'
        exact isIrreducible_of_equiv ((subrepresentationEquiv P S').trans φ).symm
          (LengthTwo.isIrreducible_gradedRep_of_covBy d₁)
      · obtain ⟨φ⟩ := nonempty_equiv_quotientRep_top P.representation S'
        exact isIrreducible_of_equiv φ.symm
          (LengthTwo.isIrreducible_gradedRep_of_covBy d₂)
  · obtain ⟨-, ⟨eS⟩, ⟨eQ⟩⟩ := hall S h₀ h₁
    exact ⟨⟨(normalizedJacquetEquiv T 𝔅 (subrepresentationEquiv P S)).trans eS⟩, ⟨eQ⟩⟩

end Assembly

/-- The equal-block structure follows from reducibility of the adjacent
binary product and the geometric and exact Jacquet formulas. -/
theorem adjacentSupercuspidalProductStructure_of_reducibility
    (F : LocalFieldPackage.{uF}) (T : F.TopologicalData)
    (hred : AdjacentSupercuspidalProductReducibilityStatement.{uF, uV} F T) :
    AdjacentSupercuspidalProductStructureStatement.{uF, uV} F T := by
  let := T.topology
  intro k hk ρ ρ' h C X Y P
  have heq : (T.binaryNormalizedProductFunctor k k).obj (ρ.obj, ρ'.obj) = P :=
    BinaryProductBridge.binaryNormalizedProductFunctor_obj_eq_twoBlocks F T hk hk ρ.obj ρ'.obj
  have hr : ¬ P.IsIrreducible := by
    rw [← heq]
    exact hred k hk ρ ρ' h
  obtain ⟨hComposition, hJacquet⟩ := adjacentStructure F T hk
    (nonassociatedJacquetSubquotients F T (k + k))
    (associatedJacquetFiltration F T (k + k)) ρ ρ' h
  obtain ⟨hLength, hUnique, hIrreducible⟩ := hComposition hr
  exact ⟨hLength, hUnique, fun S hbot htop =>
    ⟨(hIrreducible S hbot htop).1, (hIrreducible S hbot htop).2,
      hJacquet S hbot htop⟩⟩

end Langlands.AllFieldBZ.Classification.TwoSupercuspidalAdjacent

namespace Langlands.AllFieldBZ.Classification

universe uF uV

/-- The length-two and normalized Jacquet structure of an adjacent supercuspidal product. -/
theorem adjacentSupercuspidalProductStructure (F : LocalFieldPackage.{uF})
    (T : F.TopologicalData) :
    AdjacentSupercuspidalProductStructureStatement.{uF, uV} F T :=
  TwoSupercuspidalAdjacent.adjacentSupercuspidalProductStructure_of_reducibility
    F T (adjacentSupercuspidalProductReducibility F T)

end Langlands.AllFieldBZ.Classification
