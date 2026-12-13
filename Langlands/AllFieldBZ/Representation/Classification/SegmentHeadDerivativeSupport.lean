import Langlands.AllFieldBZ.Representation.Classification.SegmentTruncationObstruction
import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleDerivativeProof
import Langlands.AllFieldBZ.Representation.Classification.SegmentProductDerivativeConstituentSupport
import Langlands.AllFieldBZ.Representation.Derivative.FiniteTopLine
import Langlands.AllFieldBZ.Representation.Derivative.RestrictionBridge
import Langlands.AllFieldBZ.Representation.Derivative.TopLine

/-! Top lines and terminal support of derivatives of special representations. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

open CategoryTheory

namespace Langlands.AllFieldBZ.Classification.HeadDerivative

open Langlands.GeneralLinear LocalFieldPackage.TopologicalData Langlands.AllFieldBZ.Derivative Langlands.HarmonicAnalysis
open SegmentSocleDerivativeConstituentSupport
open Langlands.SmoothRep (hasFiniteLength_of_iso hasFiniteLength_of_isIrreducible)
open Langlands.Derivative.ProductDerivativesFiniteLength (isFiniteLength_of_finiteDimensional)

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)
private theorem nontrivial_top_of_injective
    (hBZ : OrderedCuspidalProductNoDegenerateSubmodules.{uF,uV} F T)
    (ψ : @UnitaryAdditiveCharacter F.Carrier _ T.topology)
    {n : ℕ} (hn : 0 < n) :
    letI := T.topology
    ∀ (B : BlockShape n)
      (A : ∀ i : Fin B.length,
        SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := B.size i)),
      (∀ i j : Fin B.length, i < j →
        (⟨B.size j, (A j).isoClass⟩ :
          Σ d : ℕ, SupercuspidalClass.{uV,uF} (F := F.Carrier) (n := d)) ≠
          ⟨B.size i, T.supercuspidalClassRealPowerTwist (B.size i) 1 (A i).isoClass⟩) →
      ∀ (P : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear n F.Carrier))
        (f : P ⟶ (T.normalizedProductInductionFunctor B).obj (fun i => (A i).obj)),
        Function.Injective (SmoothRep.hom f) → Nontrivial P →
        Nontrivial ((generalLinearDerivative T ψ n n le_rfl).obj P) := by
  let _ := T.topology
  cases n with
  | zero => omega
  | succ N =>
    intro B A hord P f hf hP
    let R := generalLinearRestriction.{uF,max uF uV} T N
    let : Nontrivial (R.obj P) := hP
    let g := R.map f
    have hg : Function.Injective (SmoothRep.hom g) := hf
    let U := (SmoothRep.hom g).range
    have hU : U ≠ ⊥ := Langlands.Derivative.LevelCalculus.range_ne_bot g hg
    have hD := hBZ ψ N B A hord U hU
    let D := mirabolicDerivativeOfOrder.{uF,max uF uV} T ψ N (N + 1)
      ⟨Nat.zero_lt_succ N, le_rfl⟩
    have hR : Nontrivial (D.obj (R.obj P)) :=
      (Langlands.Derivative.LevelCalculus.nontrivial_iff_of_iso
        (D.mapIso (Langlands.Derivative.LevelCalculus.isoRange g hg))).mpr hD
    rw [RestrictionBridge.generalLinearDerivative_succ_obj_eq T ψ le_rfl
      ⟨Nat.zero_lt_succ N, le_rfl⟩ P]
    exact hR

/-- The decreasing product has no later factor equal to the positive unit
shift of an earlier one. Thus its special subobject has full level. -/
theorem top_nontrivial (ψ : @UnitaryAdditiveCharacter F.Carrier _ T.topology)
    (Δ : Segment.{uV,uF} T) :
    letI := T.topology
    ∀ π : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier),
      T.IsSegmentHead Δ π →
      Nontrivial ((generalLinearDerivative T ψ Δ.degree Δ.degree le_rfl).obj π) := by
  let _ := T.topology
  intro π hπ
  obtain ⟨A, hA, _⟩ := id hπ
  obtain ⟨hi, j, hj, _⟩ := (segmentOppositeEndpoints T Δ A hA π).2.mp hπ
  let B := BlockShape.uniform Δ.length Δ.rank Δ.rank_pos
  let C := fun i : Fin Δ.length => T.segmentFactor Δ A i.rev
  let : π.representation.IsIrreducible := hi
  refine nontrivial_top_of_injective T (orderedCuspidalProductNoDegenerateSubmodules.{uF,uV} F T)
    ψ Δ.degree_pos B C ?_ π (SmoothRep.ofHom j) hj
    (IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear Δ.degree F.Carrier))
      π.representation.asModule)
  intro i j hij heq
  have hclass := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
  let ρ : CuspidalDatum.{uV,uF} T := ⟨Δ.rank, Δ.rank_pos, A.isoClass⟩
  have he : ρ.twist (j.rev.val : ℝ) = (ρ.twist (i.rev.val : ℝ)).twist 1 :=
    congrArg (CuspidalDatum.mk Δ.rank Δ.rank_pos) hclass
  rw [CuspidalDatum.twist_twist] at he
  have hh : (j.rev.val : ℤ) = 1 + (i.rev.val : ℤ) := by
    apply ρ.integralTwist_injective (cuspidalIntegralTwistFreeness T)
    simpa using he
  have := Fin.rev_lt_rev.mpr hij
  omega

private def line_of_positive_rank
    (ψ : @UnitaryAdditiveCharacter F.Carrier _ T.topology)
    (n : ℕ) (hn : 0 < n) :
    letI := T.topology
    ∀ A : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear n F.Carrier),
      A.IsIrreducible → IsAdmissible A.representation →
      Nontrivial ((generalLinearDerivative T ψ n n le_rfl).obj A) →
      ((generalLinearDerivative T ψ n n le_rfl).obj A) ≃ₗ[ℂ] ℂ := by
  let _ := T.topology
  cases n with
  | zero => omega
  | succ N => exact topDerivativeLineEquiv T ψ N

variable (ψ : @UnitaryAdditiveCharacter F.Carrier _ T.topology)

/-- The full derivative of an individual special head is a complex line. -/
theorem top_line (Δ : Segment.{uV,uF} T)
    (π : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier))
    (hπ : T.IsSegmentHead Δ π) :
    letI := T.topology
    Module.finrank ℂ ((generalLinearDerivative T ψ Δ.degree Δ.degree le_rfl).obj π) = 1 := by
  let := T.topology
  have hi : π.IsIrreducible := hπ.choose_spec.2.1
  let e := line_of_positive_rank T ψ Δ.degree Δ.degree_pos π hi
    (CuspidalSupport.cuspidalEmbedding F T _ π hi).1 (top_nontrivial T ψ Δ π hπ)
  exact e.finrank_eq.trans (Module.finrank_self ℂ)

private theorem topDerivative_finrank_of_cast {a b : ℕ} (e : a = b) :
    letI := T.topology
    ∀ X : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear b F.Carrier),
      Module.finrank ℂ ((topDerivative T ψ b).obj X) =
        Module.finrank ℂ ((generalLinearDerivative T ψ a a le_rfl).obj (e.symm ▸ X)) := by
  subst b
  let := T.topology
  intro X
  change Module.finrank ℂ ((generalLinearRankCast T (Nat.sub_self a)).obj
    ((generalLinearDerivative T ψ a a le_rfl).obj X)) = _
  exact OrderedCuspidalProductNondegeneracy.finrank_generalLinearRankCast T (Nat.sub_self a) _

private theorem twoBlock_target_divisible {r a b n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a + b = n) (hA : r ∣ a) (hB : r ∣ b) :
    ∀ i, r ∣ (BlockShape.ofPair a b ha hb h).size i := by
  intro i
  change Fin 2 at i
  fin_cases i
  · exact hA
  · exact hB

private theorem support_of_head (Δ : Segment.{uV,uF} T)
    (π : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier))
    (hπ : T.IsSegmentHead Δ π)
    (D : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier))
    (hi : letI := T.topology; D.IsIrreducible)
    (ho : letI := T.topology; SmoothRep.IsSubquotient D π) :
    T.IsSupercuspidalSupport D Δ.cuspidalContent := by
  let := T.topology
  obtain ⟨A, hA, _, q, hq, _⟩ := hπ
  have hq' : SmoothRep.IsSubquotient π (T.segmentInduced Δ A) :=
    SmoothRep.IsQuotient.isSubquotient ⟨SmoothRep.ofHom q, hq⟩
  exact ⟨Δ.length, fun i => Δ.member i, rfl, by simp [Segment.member, Nat.mul_comm],
    T.segmentFactor Δ A, T.segmentFactor_isRepresentedBy Δ hA, hi,
    smoothSubquotientTransitivity ℂ _ _ _ _ ho hq'⟩

private theorem terminal_of_length {Δ Γ : Segment.{uV,uF} T}
    (hl : Γ.length ≤ Δ.length) (hb : Γ.base = Δ.member (Δ.length - Γ.length)) :
    Segment.IsTerminalTruncation (some Γ) Δ := by
  have he (i : ℕ) : Γ.member i = Δ.member (i + (Δ.length - Γ.length)) := by
    simp only [Segment.member, hb, CuspidalDatum.twist_twist, Nat.cast_add]
  constructor
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨_, by omega, (he i).symm⟩
  · have := Γ.length_pos
    refine ⟨Γ.length - 1, by omega, ?_⟩
    rw [he, show Γ.length - 1 + (Δ.length - Γ.length) = Δ.length - 1 by omega]
    rfl

private theorem cast_head_case {Δ Γ : Segment.{uV,uF} T}
    (ht : Segment.IsTerminalTruncation (some Γ) Δ) {a : ℕ} (e : Γ.degree = a) :
    letI := T.topology
    ∀ X Y : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear a F.Carrier),
      (X ≅ Y) → T.IsSegmentHead Γ (e.symm ▸ Y) →
      X.HasFiniteLength ∧ ∀ D : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear a F.Carrier),
        D.IsIrreducible → SmoothRep.IsSubquotient D X →
        ∃ (s : Multiset (CuspidalDatum.{uV,uF} T)) (A : Option (Segment.{uV,uF} T)),
          T.IsSupercuspidalSupport D s ∧ Segment.IsTerminalTruncation A Δ ∧
          {ρ | ρ ∈ s} = Segment.optionalSupport A := by
  subst a
  let := T.topology
  intro X Y u hY
  have hi : Y.IsIrreducible := hY.choose_spec.2.1
  refine ⟨hasFiniteLength_of_iso u.symm (hasFiniteLength_of_isIrreducible hi), ?_⟩
  intro D hD ho
  exact ⟨Γ.cuspidalContent, some Γ, support_of_head T Γ Y hY D hD (ho.of_iso_right u),
    ht, Set.ext (fun ρ => Γ.mem_cuspidalContent ρ)⟩

/-- A derivative of a segment head has finite length. Each simple constituent
has the support of a terminal truncation, possibly empty. -/
theorem single (Δ : Segment.{uV,uF} T)
    (π : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier))
    (hπ : T.IsSegmentHead Δ π) (k : ℕ) (hk : k ≤ Δ.degree) :
    letI := T.topology
    let X := (generalLinearDerivative T ψ Δ.degree k hk).obj π
    X.HasFiniteLength ∧ ∀ D : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear (Δ.degree - k) F.Carrier),
      D.IsIrreducible → SmoothRep.IsSubquotient D X →
      ∃ (s : Multiset (CuspidalDatum.{uV,uF} T)) (A : Option (Segment.{uV,uF} T)),
        T.IsSupercuspidalSupport D s ∧ Segment.IsTerminalTruncation A Δ ∧
        {ρ | ρ ∈ s} = Segment.optionalSupport A := by
  let := T.topology
  by_cases hz : k = 0
  · subst k
    exact cast_head_case T (Γ := Δ) (Δ := Δ) ⟨Set.Subset.rfl, Δ.last_mem_support⟩
      rfl π π (Iso.refl _) hπ
  by_cases he : k = Δ.degree
  · subst k
    let X := (generalLinearDerivative T ψ Δ.degree Δ.degree le_rfl).obj π
    let : Module.Finite ℂ X := Module.finite_of_finrank_eq_succ (top_line T ψ Δ π hπ)
    refine ⟨isFiniteLength_of_finiteDimensional X.representation, ?_⟩
    intro D hD _
    have e := Nat.sub_self Δ.degree
    have hs := support_zero T ((generalLinearRankCast T e).obj D) (irreducible_rankCast T e D hD)
    exact ⟨0, none, (support_rankCast_iff T e D 0).mp hs, trivial, by simp [Segment.optionalSupport]⟩
  let a := Δ.degree - k
  have ha : 0 < a := Nat.sub_pos_of_lt (by omega)
  have hk0 : 0 < k := by omega
  have hab : a + k = Δ.degree := Nat.sub_add_cancel hk
  let C := BlockShape.ofPair a k ha hk0 hab
  by_cases hdiv : Δ.rank ∣ k
  · have haDiv : Δ.rank ∣ a := Nat.dvd_sub (Nat.dvd_mul_left Δ.rank Δ.length) hdiv
    obtain ⟨Γ, hΓ, A, hA, ⟨e⟩⟩ :=
      (divisibleBlockSegmentJacquet F T Δ π C (twoBlock_target_divisible ha hk0 hab haDiv hdiv)).2 hπ
    have hB := top_line T ψ (Γ (1 : Fin 2)) _ (hA (1 : Fin 2)).2.2
    have hBline : Module.finrank ℂ ((topDerivative T ψ k).obj (A (1 : Fin 2))) = 1 :=
      (topDerivative_finrank_of_cast T ψ (hΓ (1 : Fin 2)) _).trans hB
    obtain ⟨eX⟩ := derivative_iso_first_of_twoBlockJacquet T ψ ha hk0 hab hk
      (rfl : Δ.degree - k = a) π A ⟨SmoothRep.mkIso e⟩ hBline
    have hl : (Γ (0 : Fin 2)).length = a / Δ.rank := (hA (0 : Fin 2)).1
    have hle : (Γ (0 : Fin 2)).length ≤ Δ.length := by
      rw [hl, Nat.div_le_iff_le_mul_add_pred Δ.rank_pos, Nat.mul_comm Δ.rank Δ.length]
      unfold a Segment.degree
      omega
    have hb : (Γ (0 : Fin 2)).base = Δ.member (Δ.length - (Γ (0 : Fin 2)).length) := by
      have hb' := (hA (0 : Fin 2)).2.1
      change (Γ (0 : Fin 2)).base = Δ.member
        (Δ.length - (∑ j : Fin 2 with j < 0, C.size j / Δ.rank) - a / Δ.rank) at hb'
      simpa [hl, Fin.not_lt_zero] using hb'
    exact cast_head_case T (terminal_of_length T hle hb) (hΓ (0 : Fin 2)) _ _ eX (hA (0 : Fin 2)).2.2
  · obtain ⟨A, _, _, q, hq, _⟩ := hπ
    let B := BlockShape.uniform Δ.length Δ.rank Δ.rank_pos
    let τ := FiniteTensor.externalSmoothObject (fun i => (T.segmentFactor Δ A i).obj)
    have hQ := (CuspidalSupport.glCuspidalTensor.{uV,uF}
      F T Δ.degree Δ.degree_pos B (T.segmentFactor Δ A)).2.2
    have hsub : SmoothRep.IsSubquotient π ((T.normalizedParabolicInductionFunctor B).obj τ) :=
      SmoothRep.IsQuotient.isSubquotient ⟨SmoothRep.ofHom q, hq⟩
    have hJ := CuspidalSupport.uniformJacquetVanishing.{uF,uV}
      F T Δ.degree Δ.rank B C (fun _ => rfl) (1 : Fin 2) hdiv τ hQ π hsub
    let X := (generalLinearDerivative T ψ Δ.degree k hk).obj π
    let hX : Subsingleton X := subsingleton_derivative_of_jacquet T ψ ha hk0 hab hk π hJ
    refine ⟨isFiniteLength_of_finiteDimensional X.representation, ?_⟩
    intro D hD ho
    exact False.elim ((not_nontrivial_iff_subsingleton.mpr hX) (nontrivial_of_constituent T hD ho))

end Langlands.AllFieldBZ.Classification.HeadDerivative
