import Langlands.Representation.Aubert.LocalFieldSegmentMonomialTriangularityStatement
import Langlands.AllFieldBZ.Representation.Classification.MultisegmentSocleExhaustionProof
import Langlands.AllFieldBZ.Representation.Classification.OrderedSegmentProductDerivativeReduction
import Langlands.AllFieldBZ.Representation.Classification.OrderedSegmentProductSocleProof
import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleProductEmbeddingProof
import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleProductHomogeneityCheckedClosure
import Langlands.Representation.Classification.SegmentSocleInversionReduction
import Langlands.Representation.Filtration.ExactConstituentMultiplicity
import Langlands.Representation.Filtration.SubquotientAlgebraProof
import Langlands.Representation.Category.RenardFinitenessProof
import Langlands.Representation.Smooth.RenardIrreducibleExistenceProof
import Langlands.Representation.Classification.SegmentHeadDecreasingSocle
import Mathlib.Data.Nat.Factorial.Basic

/-! Multiplicity-one triangularity by successive highest derivatives. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory

namespace Langlands.Aubert.LocalFieldGraded

open AllFieldBZ (LocalFieldPackage)
open AllFieldBZ.LocalFieldPackage.TopologicalData
open AllFieldBZ.Classification
open AllFieldBZ.Derivative
open SmoothRep.FiniteLengthGrothendieckGroup
open SmoothRep.IrreducibleGrothendieckProof
open VirtualRepresentation (generator)

universe u v

variable {K : LocalFieldPackage.{u}} (T : K.TopologicalData)

private theorem weighted_lt_of_order_lt {i j B a b : ℕ} (h : i < j) (ha : a < B) :
    i * B + a < j * B + b := by
  calc
    _ < (i + 1) * B := by rw [Nat.add_mul, Nat.one_mul]; omega
    _ ≤ j * B := Nat.mul_le_mul_right B h
    _ ≤ _ := Nat.le_add_right _ _

private structure HighestDerivativeConstituent
    (ψ : @HarmonicAnalysis.UnitaryAdditiveCharacter K.Carrier _ T.topology) (N : ℕ)
    (A : letI := T.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear (N + 1) K.Carrier)) where
  order : ℕ
  order_pos : 0 < order
  order_le : order ≤ N + 1
  level_eq : letI := T.topology; level T ψ ((generalLinearRestriction T N).obj A) = order
  simple : letI := T.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear (N + 1 - order) K.Carrier)
  irreducible : letI := T.topology; simple.IsIrreducible
  embedding : letI := T.topology
    SmoothRep.IsSubrepresentation simple ((generalLinearDerivative T ψ (N + 1) order order_le).obj A)

private def chooseHighestDerivativeConstituent
    (ψ : @HarmonicAnalysis.UnitaryAdditiveCharacter K.Carrier _ T.topology)
    (hEmb : SegmentSocleProductEmbeddingStatement.{u,v})
    (hSeg : SegmentSocleDerivativeStatement.{u,max u v})
    (N : ℕ)
    (A : letI := T.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear (N + 1) K.Carrier))
    (hA : letI := T.topology; A.IsIrreducible) :
    HighestDerivativeConstituent.{u,v} T ψ N A := by
  let _ := T.topology
  apply Classical.choice
  let _ := hA
  let R := (generalLinearRestriction T N).obj A
  let _ : Nontrivial R := IsSimpleModule.nontrivial
    (MonoidAlgebra ℂ (GeneralLinear (N + 1) K.Carrier)) A.representation.asModule
  let k := level T ψ R
  have hk : 0 < k ∧ k ≤ N + 1 := ⟨LevelCalculus.level_pos T ψ R, level_le T ψ R⟩
  let J := generalLinearDerivative T ψ (N + 1) k hk.2
  let _ : Nontrivial (J.obj A) :=
    (hasNonzeroDerivative_restriction_iff T ψ hk A).1
      (LevelCalculus.hasNonzeroDerivative_level T ψ R hk.1.ne')
  have hL := segmentDerivative_preservesFiniteLength.{u,v} T ψ hEmb hSeg (N + 1) k hk.2
    A (SmoothRep.hasFiniteLength_of_isIrreducible hA)
  obtain ⟨D, hD, i, hi⟩ :=
    SmoothRep.RenardIrreducibleExistence.exists_irreducible_subrepresentation_of_finiteLength
      (J.obj A) ((SmoothRep.renardFiniteLength_iff _).2 hL)
  exact ⟨⟨k, hk.1, hk.2, rfl, D, hD, ⟨i, hi⟩⟩⟩

private theorem factorMap_of_rankZero_product
    (d : SegmentProductDatum.{max u v,u} T 0)
    (A : letI := T.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear 0 K.Carrier))
    (hA : d.IsZelevinskySocle A) (hL : letI := T.topology; d.induced.HasFiniteLength) :
    letI := T.topology
    factorMap (ofRepresentation d.induced hL) =
      generator (SmoothRep.irreducibleIsoClass A hA.2.2.1) := by
  let _ := T.topology
  have hI : d.induced.IsIrreducible :=
    Representation.isIrreducible_of_complex_finrank_eq_one _
      (SegmentProductOrderedAssembly.finrank_zeroDatum d)
  obtain ⟨e⟩ := Langlands.Classification.IsIrreducibleSocle.nonempty_equiv_of_subrepresentation
    hA.2.2 hI (Representation.IntertwiningMap.id _) Function.injective_id
  rw [factorMap_ofRepresentation, compositionFactors_irreducible _ hI]
  exact congrArg generator (SmoothRep.irreducibleIsoClass_eq_of_equiv hI hA.2.2.1 e)

set_option maxHeartbeats 2800000 in
private theorem exists_constituent_weight
    (ψ : @HarmonicAnalysis.UnitaryAdditiveCharacter K.Carrier _ T.topology)
    (hEmb : SegmentSocleProductEmbeddingStatement.{u,v})
    (hSeg : SegmentSocleDerivativeStatement.{u,max u v})
    (hHom : SegmentSocleProductHomogeneityStatement.{u,max u v} K T)
    (hProd : SegmentSocleProductHighestDerivativeStatement.{u,max u v} K T)
    (hSoc : OrderedSegmentProductSocleStatement.{u,max u v} K T) :
    letI := T.topology
    ∀ n : ℕ, ∃ w : GeneralLinear.IrreducibleIsoClass.{v,u} n K.Carrier → ℕ,
      (∀ c, w c < (n + 1).factorial) ∧
      ∀ (d : SegmentProductDatum.{max u v,u} T n)
        (A : SmoothRep.{0,u,max u v} ℂ (GeneralLinear n K.Carrier))
        (hA : d.IsZelevinskySocle A) (hL : d.induced.HasFiniteLength),
        let a := SmoothRep.irreducibleIsoClass A hA.2.2.1
        let m := factorMap (ofRepresentation d.induced hL)
        m a = 1 ∧ ∀ c, c ≠ a → m c ≠ 0 → w c < w a := by
  classical
  let _ := T.topology
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      refine ⟨fun _ => 0, by simp, ?_⟩
      intro d A hA hL a m
      have he : m = generator a := factorMap_of_rankZero_product T d A hA hL
      rw [he]
      exact ⟨by simp [generator], fun c hc hn => (hn (Finsupp.single_eq_of_ne hc)).elim⟩
    | succ N =>
      let w' (q : ℕ) (hq : q < N + 1) := (ih q hq).choose
      let C := GeneralLinear.IrreducibleIsoClass.{v,u} (N + 1) K.Carrier
      let rep (c : C) := Quotient.out c
      have hRep (c : C) : SmoothRep.irreducibleIsoClass (rep c).1 (rep c).2 = c :=
        Quotient.out_eq c
      let tag (c : C) :=
        chooseHighestDerivativeConstituent T ψ hEmb hSeg N (rep c).1 (rep c).2
      let score {A} (s : HighestDerivativeConstituent.{u,v} T ψ N A) :=
        s.order * (N + 1).factorial +
          w' (N + 1 - s.order) (by have := s.order_pos; omega)
            (SmoothRep.irreducibleIsoClass s.simple s.irreducible)
      let w (c : C) := score (tag c)
      have hSmall {q : ℕ} (hq : q < N + 1)
          (c : GeneralLinear.IrreducibleIsoClass.{v,u} q K.Carrier) :
          w' q hq c < (N + 1).factorial :=
        lt_of_lt_of_le ((ih q hq).choose_spec.1 c) (Nat.factorial_le (by omega))
      refine ⟨w, ?_, ?_⟩
      · intro c
        let s := tag c
        have hs : s.order + 1 ≤ N + 1 + 1 := Nat.add_le_add_right s.order_le 1
        have hs' : N + 1 - s.order < N + 1 := by have := s.order_pos; omega
        change score s < (N + 1 + 1).factorial
        calc
          _ < (s.order + 1) * (N + 1).factorial := by
            rw [Nat.add_mul, Nat.one_mul]
            dsimp only [score]
            exact Nat.add_lt_add_left (hSmall hs' _) _
          _ ≤ (N + 1 + 1) * (N + 1).factorial := Nat.mul_le_mul_right _ hs
          _ = _ := (Nat.factorial_succ _).symm
      · intro d A hA hL a m
        obtain ⟨eA⟩ := (SmoothRep.irreducibleIsoClass_eq_iff (rep a).2 hA.2.2.1).1 (hRep a)
        obtain ⟨_, f, hf, _⟩ := hA.2.2
        let eA' := SmoothRep.equivOfIso eA
        let fA := f.comp eA'.toIntertwiningMap
        have hfA : Function.Injective fA := hf.comp eA'.injective
        have haOcc : 0 < m a :=
          (SmoothRep.factorMap_coefficient_pos_iff d.induced hL A _).2
            (SmoothRep.IsSubrepresentation.isSubquotient ⟨SmoothRep.ofHom f, hf⟩)
        obtain ⟨k, hk, d', ho', hs', ⟨E⟩, hAbove, hLevel⟩ :=
          orderedSegmentProduct_highestDerivative T ψ hHom hProd N d hA.1 hA.2.1
        have hLevelA := hLevel (rep a).1 ⟨(rep a).2, fA, hfA⟩
        generalize hTagA : tag a = ta
        obtain ⟨p, hp₀, hp, hpa, P, hP, hPSub⟩ := ta
        have hpk : p = k := hpa.symm.trans hLevelA
        subst hpk
        have hp' : N + 1 - p < N + 1 := by omega
        let J := generalLinearDerivative T ψ (N + 1) p hp
        have hJE := generalLinearDerivativeExactness.{u,max u v} K T ψ (N + 1) p hp
        have hJL := segmentDerivative_preservesFiniteLength T ψ hEmb hSeg (N + 1) p hp
        have hJF : SmoothRep.PreservesFiniteLengthShortExact J := by
          intro first middle last incl proj _ _ _ hseq
          obtain ⟨hi, he, hq⟩ := hJE first middle last incl proj hseq.1 hseq.2.1 hseq.2.2
          exact ⟨hi, hq, he⟩
        have hL' : d'.induced.HasFiniteLength := SmoothRep.hasFiniteLength_of_iso E (hJL _ hL)
        obtain ⟨j, hj⟩ := hPSub
        let g := J.map (SmoothRep.ofHom fA)
        have hg : Function.Injective (SmoothRep.hom g) := ExactSmoothTransport.map_injective J hJE _ hfA
        let socleMap := SmoothRep.hom (j ≫ g ≫ E.hom)
        have hSocleMap : Function.Injective socleMap :=
          (SmoothRep.equivOfIso E).injective.comp (hg.comp hj)
        obtain ⟨_, _, _, hSocle⟩ := hSoc _ d' ho' hs'
        have hPS : d'.IsZelevinskySocle P :=
          ⟨ho', hs', hSocle.of_subrepresentation ⟨hP, socleMap, hSocleMap⟩⟩
        let a' := SmoothRep.irreducibleIsoClass P hP
        let m' := factorMap (ofRepresentation d'.induced hL')
        have hInd : m' a' = 1 ∧ ∀ c, c ≠ a' → m' c ≠ 0 → w' _ hp' c < w' _ hp' a' :=
          (ih _ hp').choose_spec.2 d' P hPS hL'
        have hClass : ofRepresentation (J.obj d.induced) (hJL _ hL) =
            ofRepresentation d'.induced hL' := ofObject_eq_of_iso E
        have hDetA : ∃ (B : SmoothRep.{0,u,max u v} ℂ (GeneralLinear (N + 1) K.Carrier))
            (hB : B.IsIrreducible), SmoothRep.irreducibleIsoClass B hB = a ∧
              SmoothRep.IsSubquotient P (J.obj B) :=
          ⟨(rep a).1, (rep a).2, hRep a, SmoothRep.IsSubrepresentation.isSubquotient ⟨j, hj⟩⟩
        have hBound (S : Finset C)
            (hDet : ∀ c ∈ S,
              ∃ (B : SmoothRep.{0,u,max u v} ℂ (GeneralLinear (N + 1) K.Carrier))
                (hB : B.IsIrreducible), SmoothRep.irreducibleIsoClass B hB = c ∧
                  SmoothRep.IsSubquotient P (J.obj B)) :
            ∑ c ∈ S, m c ≤ 1 := by
          have h := SmoothRep.sum_factorMap_coefficient_le_exactImage J hJF hJL d.induced hL P hP S hDet
          rw [hClass] at h
          exact h.trans_eq hInd.1
        have ha₁ := hBound {a} (by
          intro c hc
          rw [Finset.mem_singleton.mp hc]
          exact hDetA)
        simp only [Finset.sum_singleton] at ha₁
        have hma : m a = 1 := by omega
        have hwa : w a = p * (N + 1).factorial + w' _ hp' a' :=
          congrArg (fun s => score s) hTagA
        refine ⟨hma, ?_⟩
        intro c hc hm
        have hPosC : 0 < m c := by
          have := SmoothRep.factorMap_coefficient_nonneg d.induced hL c
          change 0 ≤ m c at this
          omega
        have hOccC : SmoothRep.IsSubquotient (rep c).1 d.induced :=
          (SmoothRep.factorMap_coefficient_pos_iff d.induced hL _ (rep c).2).1
            (by simpa only [hRep] using hPosC)
        generalize hTagC : tag c = tc
        obtain ⟨q, hq₀, hq, _, Q, hQ, hQSub⟩ := tc
        have hq' : N + 1 - q < N + 1 := by omega
        let c' := SmoothRep.irreducibleIsoClass Q hQ
        have hwc : w c = q * (N + 1).factorial + w' _ hq' c' :=
          congrArg (fun s => score s) hTagC
        let Jc := generalLinearDerivative T ψ (N + 1) q hq
        have hExact := generalLinearDerivativeExactness.{u,max u v} K T ψ (N + 1) q hq
        have hOccQ : SmoothRep.IsSubquotient Q (Jc.obj d.induced) :=
          smoothSubquotientTransitivity ℂ _ _ _ _ (SmoothRep.IsSubrepresentation.isSubquotient hQSub)
            (ExactSmoothTransport.map_isSubquotient Jc hExact hOccC)
        have hqp : q ≤ p := by
          by_contra! hlt
          exact (not_nontrivial_iff_subsingleton.mpr (hAbove q hq hlt))
            (SegmentSocleDerivativeConstituentSupport.nontrivial_of_constituent T hQ hOccQ)
        rcases lt_or_eq_of_le hqp with hlt | heq
        · rw [hwc, hwa]
          exact weighted_lt_of_order_lt hlt (hSmall hq' c')
        · have hpq := heq.symm
          subst hpq
          have hOccQ' : SmoothRep.IsSubquotient Q d'.induced := hOccQ.of_iso_right E
          have hPositive : 0 < m' c' :=
            (SmoothRep.factorMap_coefficient_pos_iff d'.induced hL' Q hQ).2 hOccQ'
          have hne : c' ≠ a' := by
            intro he
            obtain ⟨i⟩ := (SmoothRep.irreducibleIsoClass_eq_iff hQ hP).1 he
            have hDetC : ∃ (B : SmoothRep.{0,u,max u v} ℂ (GeneralLinear (N + 1) K.Carrier))
                (hB : B.IsIrreducible), SmoothRep.irreducibleIsoClass B hB = c ∧
                  SmoothRep.IsSubquotient P (J.obj B) :=
              ⟨(rep c).1, (rep c).2, hRep c,
                (SmoothRep.IsSubrepresentation.isSubquotient hQSub).of_iso_left i⟩
            have hSum := hBound {c, a} (by
              intro b hb
              rcases Finset.mem_insert.mp hb with rfl | hb
              · exact hDetC
              · rw [Finset.mem_singleton.mp hb]
                exact hDetA)
            rw [Finset.sum_insert (by simpa using hc), Finset.sum_singleton, hma] at hSum
            omega
          rw [hwc, hwa]
          exact Nat.add_lt_add_left (hInd.2 c' hne hPositive.ne') _

/-- The irreducible coefficients of ordered segment products are triangular
for the well-founded weight obtained by iterating the highest derivative. -/
theorem localFieldSegmentMonomialTriangularity_of_classification
    (hEmb : SegmentSocleProductEmbeddingStatement.{u,v})
    (hSeg : SegmentSocleDerivativeStatement.{u,max u v})
    (hHom : ∀ (K : LocalFieldPackage.{u}) (T : K.TopologicalData),
      SegmentSocleProductHomogeneityStatement.{u,max u v} K T)
    (hProd : ∀ (K : LocalFieldPackage.{u}) (T : K.TopologicalData),
      SegmentSocleProductHighestDerivativeStatement.{u,max u v} K T)
    (hSoc : ∀ (K : LocalFieldPackage.{u}) (T : K.TopologicalData),
      OrderedSegmentProductSocleStatement.{u,max u v} K T)
    (hExh : ∀ (K : LocalFieldPackage.{u}) (T : K.TopologicalData),
      MultisegmentSocleExhaustionStatement.{u,v} K T) :
    LocalFieldSegmentMonomialTriangularityStatement.{u,v} := by
  intro K T n hn
  let _ := T.topology
  let _ := T.valuativeRel
  let _ := T.localField
  obtain ⟨ψ⟩ := HarmonicAnalysis.nonempty_unitaryAdditiveCharacter K.Carrier
  obtain ⟨w, _, hw⟩ :=
    exists_constituent_weight T ψ hEmb hSeg (hHom K T) (hProd K T) (hSoc K T) n
  refine ⟨(measure w).rel, (measure w).wf, ?_⟩
  intro c
  obtain ⟨A, hA, rfl⟩ := SmoothRep.IrreducibleIsoClass.exists_eq c
  obtain ⟨_, _, d, _, hd⟩ := hExh K T n A hA
  have hL := segmentSocleProduct_isFiniteLength T hn d hd.2.1
  exact ⟨d, hd.1, hd.2.1, hL, hw d A hd hL⟩

/-- Successive highest derivatives give the multiplicity-one triangularity
of ordered segment-socle products. -/
theorem localFieldSegmentMonomialTriangularity :
    LocalFieldSegmentMonomialTriangularityStatement.{u,v} :=
  localFieldSegmentMonomialTriangularity_of_classification
    segmentSocleProductEmbedding segmentSocleDerivative
    segmentSocleProductHomogeneity segmentSocleProductHighestDerivative
    orderedSegmentProductSocle multisegmentSocleExhaustion

end Langlands.Aubert.LocalFieldGraded
