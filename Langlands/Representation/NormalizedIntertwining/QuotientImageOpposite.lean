import Langlands.Representation.Classification.A6iiSegment
import Langlands.Representation.NormalizedIntertwining.QuotientImageDatum
import Langlands.Representation.Classification.TemperedOppositeImage
import Langlands.Representation.Classification.SquareIntegrableLanglandsClassificationReduction
import Langlands.Representation.Classification.SquareIntegrableEqualExponentGroupingProof
import Langlands.Representation.Classification.TemperedBlockUniquenessProof
import Langlands.Representation.Induction.OppositeProductReversalProof

/-!
# The reversed product of twisted blocks as an opposite induction

Let `δ_i ⊗ |det|^{s_i}` be twisted unitary square-integrable blocks with
`Re(s_1) ≥ ⋯ ≥ Re(s_r)`, grouped into Langlands data in tempered form `t` (maximal
runs of equal real parts). The product `I(wδ, ws)` in the reversed order is
isomorphic to the normalized opposite induction, from the standard parabolic of the
shape of `t`, of the real Levi twist of the tensor product of the blocks of `t`.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.QuotientImage

open CategoryTheory GeneralLinear Classification

universe uF uV uW

/-- Two groupings of the same index set, one by strictly decreasing values of `u` and
one by strictly decreasing values of `-u` after a permutation `w`, are reverse to one
another. -/
theorem reversed_grouping {m m' r : ℕ} (u : Fin m → ℝ) (hu : StrictAnti u)
    (b : Fin m' → ℝ) (hb : StrictAnti b) (q : Fin r → Fin m) (hq : Function.Surjective q)
    (q' : Fin r → Fin m') (hq' : Function.Surjective q') (w : Fin r ≃ Fin r)
    (h : ∀ i, b (q' i) = -u (q (w i))) :
    ∃ hm : m' = m, ∀ i, q (w i) = Fin.rev (Fin.cast hm (q' i)) := by
  let g : Fin m → ℝ := fun j => -u (Fin.rev j)
  have hg : StrictAnti g := by
    intro a c hac
    simp only [g, neg_lt_neg_iff]
    exact hu (Fin.rev_lt_rev.mpr hac)
  have hrange : Set.range g = Set.range b := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := hq (Fin.rev j)
      refine ⟨q' (w.symm i), ?_⟩
      rw [h, Equiv.apply_symm_apply, hi]
    · rintro ⟨j', rfl⟩
      obtain ⟨i, rfl⟩ := hq' j'
      exact ⟨Fin.rev (q (w i)), by simp only [g, Fin.rev_rev, h]⟩
  let e : Fin m ≃ Fin m' := (Equiv.ofInjective g hg.injective).trans
    ((Set.equivOfEq hrange).trans (Equiv.ofInjective b hb.injective).symm)
  have hm : m' = m := by simpa using (Fintype.card_congr e).symm
  subst hm
  have hgb : b = g := (StrictAnti.range_inj_of_wellFoundedGT hb hg).mp hrange.symm
  refine ⟨rfl, fun i => ?_⟩
  have hi := h i
  rw [hgb] at hi
  simp only [g, neg_inj] at hi
  simpa using (hu.injective hi).symm

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

/-- Products whose blocks match along an order isomorphism of block indices, up to
rank transport, are isomorphic. -/
theorem nonempty_productInduced_iso {n : ℕ} (B C : BlockShape n)
    (σ : letI := T.topology
      ∀ i, SmoothRep.{0, uF, uW} ℂ (GeneralLinear (B.size i) F.Carrier))
    (τ : letI := T.topology
      ∀ j, SmoothRep.{0, uF, uW} ℂ (GeneralLinear (C.size j) F.Carrier))
    (a : Fin B.length ≃o Fin C.length) (hσ : ∀ i, letI := T.topology; RankIso (σ i) (τ (a i))) :
    letI := T.topology
    Nonempty ((T.normalizedProductInductionFunctor B).obj σ ≅
      (T.normalizedProductInductionFunctor C).obj τ) := by
  let := T.topology
  rcases B with ⟨r, b, hb, hsum⟩
  rcases C with ⟨s, c, hc, hsum'⟩
  have hrs : r = s := by simpa using Fintype.card_congr a.toEquiv
  subst s
  have ha : a = OrderIso.refl (Fin r) := Subsingleton.elim _ _
  subst ha
  have hbc : b = c := funext fun i => (hσ i).rank_eq
  subst hbc
  exact ⟨(T.normalizedProductInductionFunctor _).mapIso
    (Pi.isoMk fun i => Classical.choice (RankIso.iff_nonempty_iso.1 (hσ i)))⟩

/-- Real twists commute with rank transport. -/
theorem segmentFactor_cast {r s : ℕ} (hr : r = s)
    (A : letI := T.topology; SmoothRep.{0, uF, uW} ℂ (GeneralLinear s F.Carrier)) (c : ℝ) :
    T.segmentFactor (hr.symm ▸ A) c = hr.symm ▸ T.segmentFactor A c := by
  cases hr
  rfl

/-- A product of blocks sharing one real exponent `c`, whose untwisted factors match
square-integrable unitary factors of a product isomorphic to `τ`, is rank-isomorphic to
the twist of `τ` by `c`. -/
theorem rankIso_productInduced_segmentFactor {m m' : ℕ} (hm : 0 < m)
    (S : BlockShape m) (C : BlockShape m')
    (Z : letI := T.topology
      ∀ k, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (S.size k) F.Carrier))
    (σ : letI := T.topology
      ∀ k, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (C.size k) F.Carrier))
    (c : ℝ) (τ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear m' F.Carrier))
    (bij : Fin S.length ≃ Fin C.length)
    (hσ : ∀ k, letI := T.topology
      Representation.IsIrreducible (σ k).representation ∧
        T.IsSquareIntegrable (σ k).representation ∧ IsUnitarizable (σ k).representation)
    (hbij : ∀ k, letI := T.topology; RankIso (T.segmentFactor (Z k) (-c)) (σ (bij k)))
    (hC : letI := T.topology; Nonempty ((T.normalizedProductInductionFunctor C).obj σ ≅ τ)) :
    letI := T.topology
    RankIso ((T.normalizedProductInductionFunctor S).obj Z) (T.segmentFactor τ c) := by
  let := T.topology
  obtain ⟨E1⟩ := Classification.A6ii.commonExponentIso.{uF, max uF uV} F T hm S Z c
  have hZ : ∀ k, Representation.IsIrreducible (T.segmentFactor (Z k) (-c)).representation ∧
      T.IsSquareIntegrable (T.segmentFactor (Z k) (-c)).representation ∧
      IsUnitarizable (T.segmentFactor (Z k) (-c)).representation :=
    fun k => (RankIso.block_iff (hbij k)).2 (hσ (bij k))
  have hP := ((rankIso_productInduced_iff (temperedBlockUniqueness.{uF, uV} F T) hm S C
    (fun k => T.segmentFactor (Z k) (-c)) σ hZ hσ).2 ⟨bij, hbij⟩).trans
      (RankIso.of_iso hC.some)
  exact (RankIso.of_iso E1).trans (RankIso.segmentFactor hP c)

open RelativeOppositeImage TemperedOppositeImage in
/-- The opposite induction of the Levi twist of a tempered datum is the upper product of
the twisted blocks in the reversed order. -/
theorem nonempty_reversedProduct_iso_opposite {N : ℕ}
    (t : T.TemperedLanglandsDatum.{max uF uV, uF} N) :
    letI := T.topology
    Nonempty ((T.normalizedProductInductionFunctor.{uF, max uF uV} t.shape.reverse).obj
        (fun j => T.twistedBlocks t.shape t.blocks t.exponent j.rev) ≅
      opposite T t.shape (twistedTensor T t)) := by
  let := T.topology
  obtain ⟨Erev, -, -⟩ := glOppositeProductReversal.{uF, max uF uV} p F T N t.shape
    (fun j => (T.twistedBlocks t.shape t.blocks t.exponent j : Type (max uF uV)))
    (fun j => (T.twistedBlocks t.shape t.blocks t.exponent j).representation)
    (fun j => (T.twistedBlocks t.shape t.blocks t.exponent j).isSmooth)
  exact ⟨SmoothRep.mkIso (Erev.symm.trans (Representation.Equiv.refl _))⟩

/-- Heterogeneously equal representations of general linear groups of equal rank are
rank-isomorphic. -/
theorem rankIso_of_heq {m m' : ℕ}
    {A : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear m F.Carrier)}
    {B : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear m' F.Carrier)}
    (h : m = m') (hAB : HEq A B) :
    letI := T.topology
    RankIso A B := by
  let := T.topology
  subst h
  exact RankIso.of_iso (eqToIso (eq_of_heq hAB))

open RelativeOppositeImage TemperedOppositeImage in
/-- The reversed product `I(wδ, ws)` is isomorphic to the opposite induction of the
real Levi twist of the tensor of the blocks of a grouping `t` of the twisted blocks
into Langlands data in tempered form. -/
theorem nonempty_reversed_iso_opposite {N : ℕ} {B : BlockShape N}
    (δ : Blocks.{uF, max uF uV} T B) (hδ : IsUnitarySquareIntegrableBlocks.{uF, uV} T δ)
    (s : Fin B.length → ℂ) (hs : Antitone fun i => (s i).re)
    (t : T.TemperedLanglandsDatum.{max uF uV, uF} N)
    (q : Fin B.length → Fin t.shape.length) (hqs : Function.Surjective q)
    (hqexp : ∀ i, (s i).re = t.exponent (q i))
    (C : ∀ j, BlockShape (t.shape.size j))
    (ec : ∀ j, Fin (C j).length ≃ {i : Fin B.length // q i = j})
    (σC : letI := T.topology
      ∀ j k, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((C j).size k) F.Carrier))
    (hC : ∀ j, letI := T.topology
      Nonempty ((T.normalizedProductInductionFunctor.{uF, max uF uV} (C j)).obj (σC j) ≅
        t.blocks j))
    (hσC : ∀ j k, letI := T.topology
      RankIso (σC j k) (T.segmentFactor (twistedBlocks T B δ s (ec j k).val)
        (-(s (ec j k).val).re)))
    (hSI : ∀ i, letI := T.topology
      T.IsSquareIntegrable (T.segmentFactor (twistedBlocks T B δ s i) (-(s i).re)).representation) :
    letI := T.topology
    Nonempty (induced T (permutedShape B Fin.revPerm) (permutedBlocks Fin.revPerm δ)
        (permutedParameter Fin.revPerm s) ≅ opposite T t.shape (twistedTensor T t)) := by
  let := T.topology
  let d := squareIntegrableDatum T δ hδ s hs
  let w : Equiv.Perm (Fin B.length) := Fin.revPerm
  let B' := permutedShape B w
  let Yb : ∀ i' : Fin B'.length,
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (B'.size i') F.Carrier) :=
    fun i' => twistedBlocks T B δ s (w⁻¹ i')
  have hwinv : ∀ i', w⁻¹ i' = Fin.rev i' := fun i' => by
    change Fin.revPerm.symm i' = _
    rw [Fin.revPerm_symm]
    rfl
  have hle : ∀ a b : Fin B.length, a ≤ b → (s (w⁻¹ a)).re ≤ (s (w⁻¹ b)).re :=
    fun a b hab => hs (by rw [hwinv, hwinv]; exact Fin.rev_le_rev.mpr hab)
  have ha : Antitone (fun i' : Fin B'.length => -(s (w⁻¹ i')).re) :=
    fun i j hij => neg_le_neg (hle i j hij)
  obtain ⟨D', b', q', hb', -, hq's, ha', S', e', h', -, hc'⟩ :=
    orderedExponentGrouping N B' _ ha
  obtain ⟨hm, hqq⟩ := reversed_grouping t.exponent t.strictAnti b' hb' q hqs q' hq's
    (w⁻¹ : Equiv.Perm (Fin B.length)) (fun i' => by rw [← ha' i', hqexp])
  let E' : ((j : Fin D'.length) × Fin (S' j).length) ≃ Fin B'.length :=
    (Equiv.sigmaCongrRight e').trans (Equiv.sigmaFiberEquiv q')
  let h'' : ∀ a : (j : Fin D'.length) × Fin (S' j).length, (S' a.1).size a.2 = B'.size (E' a) :=
    fun a => h' a.1 a.2
  obtain ⟨ereg⟩ := Parabolic.orderedProductRegrouping.{uF, max uF uV} F T N B' D' S' E'
    h'' hc' Yb
  -- every rank-twisted block of the grouped datum
  let X : ∀ i : Fin B.length,
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (B.size i) F.Carrier) :=
    fun i => T.segmentFactor (twistedBlocks T B δ s i) (-(s i).re)
  have hblock : ∀ i, Representation.IsIrreducible (X i).representation ∧
      T.IsSquareIntegrable (X i).representation ∧ IsUnitarizable (X i).representation :=
    fun i => normalized_block_of_isSquareIntegrable d i (hSI i)
  have key : ∀ a b : Fin B.length, a = b → RankIso (X a) (X b) := by
    rintro a _ rfl
    exact RankIso.refl _
  have keyc : ∀ (i' : Fin B'.length) (c₁ c₂ : ℝ), c₁ = c₂ →
      RankIso (T.segmentFactor (Yb i') c₁) (T.segmentFactor (Yb i') c₂) := by
    rintro i' c₁ _ rfl
    exact RankIso.refl _
  obtain ⟨erev⟩ := nonempty_reversedProduct_iso_opposite T t
  refine ⟨ereg ≪≫ (nonempty_productInduced_iso T D' t.shape.reverse _
    (fun j => T.twistedBlocks t.shape t.blocks t.exponent j.rev) (Fin.castOrderIso hm) ?_).some ≪≫
      erev⟩
  intro j'
  let jj := Fin.rev (Fin.cast hm j')
  let c := t.exponent jj
  have hfib : ∀ i' : Fin B'.length, q' i' = j' → q (w⁻¹ i') = jj := fun i' hi' =>
    (hqq i').trans (congrArg (fun x => Fin.rev (Fin.cast hm x)) hi')
  have hexp : ∀ k, (s (w⁻¹ (E' ⟨j', k⟩))).re = c := fun k =>
    (hqexp _).trans (congrArg t.exponent (hfib _ (e' j' k).property))
  let σ2 : ∀ k, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((C jj).size k) F.Carrier) :=
    σC jj
  have hσ2 : ∀ k, Representation.IsIrreducible (σ2 k).representation ∧
      T.IsSquareIntegrable (σ2 k).representation ∧ IsUnitarizable (σ2 k).representation :=
    fun k => (RankIso.block_iff (hσC jj k).symm).1 (hblock _)
  let fib : {i' : Fin B'.length // q' i' = j'} ≃ {i : Fin B.length // q i = jj} :=
    { toFun := fun x => ⟨w⁻¹ x.1, hfib x.1 x.2⟩
      invFun := fun y => ⟨w y.1, by
        have h1 : q y.1 = Fin.rev (Fin.cast hm (q' (w y.1))) :=
          (congrArg q (w.symm_apply_apply y.1)).symm.trans (hqq (w y.1))
        have h2 : Fin.cast hm j' = Fin.cast hm (q' (w y.1)) :=
          Fin.rev_injective (y.2.symm.trans h1)
        exact (Fin.cast_injective hm h2).symm⟩
      left_inv := fun x => Subtype.ext (w.apply_symm_apply x.1)
      right_inv := fun y => Subtype.ext (w.symm_apply_apply y.1) }
  let bij : Fin (S' j').length ≃ Fin (C jj).length := (e' j').trans (fib.trans (ec jj).symm)
  refine rankIso_productInduced_segmentFactor T (D'.positive j') (S' j') (C jj) _ σ2 c
    (t.blocks jj) bij hσ2 ?_ (hC jj)
  intro k
  have hval : ((ec jj) (bij k)).val = w⁻¹ (E' ⟨j', k⟩) := by
    simp only [bij, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  refine (RankIso.segmentFactor (rankIso_of_heq T (B := Yb (E' ⟨j', k⟩)) (h'' ⟨j', k⟩) ?_) (-c)).trans
    (((keyc _ _ _ (congrArg Neg.neg (hexp k).symm)).trans (key _ _ hval.symm)).trans
      (hσC jj (bij k)).symm)
  exact Lean.Grind.eqRec_heq _ _

end Langlands.NormalizedIntertwining.QuotientImage
