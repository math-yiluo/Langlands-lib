import Langlands.Representation.Classification.SpehPairStandard
import Langlands.Representation.Classification.SegmentHeadSupportStep
import Langlands.Representation.Category.FiniteLengthHelpers
import Langlands.Representation.Classification.CuspidalProductContragredient

/-! Multiplicity one of the Langlands head in a standard module (through the head-detecting
count of Tadić's Corollary A.6(ii)), and the resulting irreducibility criterion: a quotient of
a standard module whose irreducible subrepresentations are all quotients is irreducible. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Classification.SpehPair

open _root_.CategoryTheory GeneralLinear Geometric PadicField.TopologicalData A6ii

universe uF uV uG uW

section Kernels

variable {G : Type uG} [Group G] [TopologicalSpace G]

/-- The corestriction to the kernel of `r` of a morphism killed by `r`. -/
def toKernel {A B C : SmoothRep.{0, uG, uW} ℂ G} (f : C ⟶ A) (r : A ⟶ B)
    (h : ∀ x, SmoothRep.hom f x ∈ (SmoothRep.hom r).ker.toSubmodule) :
    C ⟶ SmoothRep.kernel r :=
  SmoothRep.ofHom
    { toLinearMap := LinearMap.codRestrict (SmoothRep.hom r).ker.toSubmodule
        (SmoothRep.hom f).toLinearMap h
      isIntertwining' := fun g => by
        ext x
        apply Subtype.ext
        exact Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom f) g x }

/-- If `S ↪ X` is killed by `r` and `q : I ↠ X`, then `S` is a subquotient of the kernel
of `q ≫ r`. -/
theorem isSubquotient_kernel_comp {I X Y S : SmoothRep.{0, uG, uW} ℂ G} (q : I ⟶ X)
    (hq : Function.Surjective (SmoothRep.hom q)) (r : X ⟶ Y) (j : S ⟶ X)
    (hj : Function.Injective (SmoothRep.hom j))
    (hjr : ∀ x, SmoothRep.hom j x ∈ (SmoothRep.hom r).ker.toSubmodule) :
    SmoothRep.IsSubquotient S (SmoothRep.kernel (q ≫ r)) := by
  let i := toKernel j r hjr
  have hi : Function.Injective (SmoothRep.hom i) := fun a b hab =>
    hj (congrArg Subtype.val hab)
  have hk : ∀ y, SmoothRep.hom (SmoothRep.kernelι (q ≫ r) ≫ q) y ∈
      (SmoothRep.hom r).ker.toSubmodule := fun y => y.property
  let r' := toKernel (SmoothRep.kernelι (q ≫ r) ≫ q) r hk
  have hr' : Function.Surjective (SmoothRep.hom r') := by
    rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := hq x
    exact ⟨⟨y, hx⟩, rfl⟩
  exact CuspidalProductContragredient.isSubquotient_of_injective_of_surjective i hi r' hr'

/-- The abstract irreducibility criterion. Let `I` have the irreducible head `L`, with every
irreducible quotient of `I` occurring only once (not a subquotient of the kernel of the
quotient map). A nonzero finite-length quotient `X` of `I` all of whose irreducible
subrepresentations are quotients of `X` is irreducible. -/
theorem isIrreducible_of_headOccursOnce {I L X : SmoothRep.{0, uG, uW} ℂ G}
    (hhead : Classification.IsIrreducibleHead I.representation L.representation)
    (hone : ∀ P : SmoothRep.{0, uG, uW} ℂ G, P.IsIrreducible → ∀ p : I ⟶ P,
      Function.Surjective (SmoothRep.hom p) → ¬ SmoothRep.IsSubquotient P (SmoothRep.kernel p))
    (q : I ⟶ X) (hq : Function.Surjective (SmoothRep.hom q))
    (hX : X.HasFiniteLength) [Nontrivial X]
    (hsub : ∀ S : SmoothRep.{0, uG, uW} ℂ G, S.IsIrreducible → ∀ j : S ⟶ X,
      Function.Injective (SmoothRep.hom j) → ∃ r : X ⟶ S, Function.Surjective (SmoothRep.hom r)) :
    X.IsIrreducible := by
  obtain ⟨S0, hS0, r, hr⟩ := SegmentHeadSupport.exists_irreducible_quotient hX
  by_cases hinj : Function.Injective (SmoothRep.hom r)
  · exact SmoothRep.isIrreducible_of_iso
      (SmoothRep.mkIso ((SmoothRep.hom r).ofBijective ⟨hinj, hr⟩)).symm hS0
  exfalso
  have hK : Nontrivial (SmoothRep.kernel r) := by
    rw [injective_iff_map_eq_zero] at hinj
    push Not at hinj
    obtain ⟨x, hx, hx0⟩ := hinj
    exact ⟨⟨⟨x, hx⟩, 0, fun h => hx0 (congrArg Subtype.val h)⟩⟩
  have hKfl := Aubert.ZelevinskyHighestDerivative.hasFiniteLength_of_injective
    (SmoothRep.kernelι r) (SmoothRep.subtype_injective X _) hX
  obtain ⟨S1, hS1, j1, hj1⟩ := SegmentHeadSupport.exists_irreducible_subrepresentation hKfl
  have hj : Function.Injective (SmoothRep.hom (j1 ≫ SmoothRep.kernelι r)) := by
    rw [SmoothRep.hom_comp]
    exact (SmoothRep.subtype_injective X _).comp hj1
  obtain ⟨r1, hr1⟩ := hsub S1 hS1 _ hj
  obtain ⟨e0⟩ := hhead.nonempty_equiv_of_quotient_of_surjective (SmoothRep.hom q) hq hS0
    (SmoothRep.hom r) hr
  obtain ⟨e1⟩ := hhead.nonempty_equiv_of_quotient_of_surjective (SmoothRep.hom q) hq hS1
    (SmoothRep.hom r1) hr1
  have hsq := isSubquotient_kernel_comp q hq r _ hj (fun x => (SmoothRep.hom j1 x).property)
  have hsq0 : SmoothRep.IsSubquotient S0 (SmoothRep.kernel (q ≫ r)) :=
    SmoothRep.IsSubquotient.of_iso_left (SmoothRep.mkIso (e1.trans e0.symm)) hsq
  have hqr : Function.Surjective (SmoothRep.hom (q ≫ r)) := by
    rw [SmoothRep.hom_comp]
    exact hr.comp hq
  exact hone S0 hS0 (q ≫ r) hqr hsq0

end Kernels

section Count

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}

/-- Every irreducible quotient of the induced representation of `D` occurs only once in it:
it is not a subquotient of the kernel of the quotient map. -/
def HeadOccursOnce {n : ℕ} (D : T.SegmentProductDatum.{max uF uV, uF} n) : Prop :=
  letI := T.topology
  ∀ L : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier), L.IsIrreducible →
    ∀ q : D.induced ⟶ L, Function.Surjective (SmoothRep.hom q) →
      ¬ SmoothRep.IsSubquotient L (SmoothRep.kernel q)

set_option maxHeartbeats 2000000 in
/-- Every datum of segment heads can be reordered, by decreasing exponents, into a
precedence-ordered datum whose irreducible quotients occur only once. -/
theorem exists_merged_headOccursOnce {n : ℕ} (hn : 0 < n)
    (D : T.SegmentProductDatum.{max uF uV, uF} n) (hh : D.HasSegmentHeads) :
    ∃ E : T.SegmentProductDatum.{max uF uV, uF} n, E.IsPrecedenceOrdered ∧
      E.HasSegmentHeads ∧ E.multisegment = D.multisegment ∧ HeadOccursOnce E := by
  let := T.topology
  let uc : ∀ l, UnitaryExponentData (T.determinantNorm (D.segments l).degree)
      (D.blocks l).representation := fun l =>
    (exists_unitaryExponent.{uF, uV} F T D hh l).2.some
  let ex : Fin D.length → ℝ := fun l => (uc l).exponent
  obtain ⟨m⟩ := exists_mergeGrouping (fun l => (D.segments l).degree)
    (fun l => (D.segments l).degree_pos) D.degree_sum ex
  refine ⟨merged D m, merged_isPrecedenceOrdered F T D m hh uc (fun l => rfl),
    merged_hasSegmentHeads D m hh, merged_multisegment D m, ?_⟩
  intro L hL qL hqL hsub
  have hA := fun l => hh l
  choose A' hrep hA'h using hA
  have hA' : ∀ l, IsIrreducibleQuotient
      (T.segmentInduced (A' l).obj (D.segments l).length (D.segments l).rank_pos).representation
      (D.blocks l).representation :=
    fun l => ⟨(hA'h l).1, (hA'h l).2.choose, (hA'h l).2.choose_spec.1⟩
  have hsq : ∀ l, T.IsSquareIntegrable
      (T.segmentFactor (D.blocks l) (-(uc l).exponent)).representation := fun l =>
    chosenUnitarySquareIntegrability.{uF, uV} F T (D.segments l).degree
      (D.segments l).degree_pos (D.blocks l) (hh l).choose_spec.2.1
      (exists_unitaryExponent.{uF, uV} F T D hh l).1 (uc l)
  obtain ⟨m₀, hm₀, hIm, c', hc', hLm⟩ := silbergerSide.{uF, uV} F T hn D m A' hA' uc
    (fun l => rfl) hsq L hL qL hqL
  rw [← CuspidalJacquetMultiplicity.oppositeFunctor_obj] at hIm hLm
  exact HeadDetectingCount.false_of_kernel_count
    (CuspidalJacquetMultiplicity.oppositeFunctor T (fineShape D m))
    (oppositeFunctor_map_injective T _) (oppositeFunctor_map_surjective T _)
    qL hqL _ m₀ hIm ⟨c', hc', hLm⟩ ⟨c', lt_of_lt_of_le hm₀ hc', hLm⟩ hsub

end Count

end Langlands.Classification.SpehPair
