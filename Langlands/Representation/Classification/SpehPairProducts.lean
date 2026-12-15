import Langlands.Representation.Classification.SegmentCenterExponent
import Langlands.Representation.Classification.A6iiDatum
import Langlands.Representation.Classification.A6iiSegment
import Langlands.Representation.Classification.SegmentProductOrderedAssembly
import Langlands.Representation.Classification.OrderedSegmentHeadProductIndependence
import Langlands.Representation.Classification.SpehSegmentParameters
import Langlands.Representation.Classification.SegmentHeadProductFiniteness
import Langlands.Representation.Classification.SegmentSocleDecreasingHead
import Langlands.Representation.Classification.SegmentConstituentRealTwistCompatibilityProof
import Langlands.Representation.Classification.RegularLanglandsHeadReduction
import Langlands.Representation.Category.FiniteLengthHelpers
import Langlands.Representation.Parabolic.ThreeBlockRegroupingAssembly
import Langlands.Representation.Parabolic.OrderedProductRegroupingProof

/-! Binary products of smooth representations on the standard two-block shape,
concatenation of two segment-product data, and the two Speh recurrences
`ν^(k/2) δ × u(δ,k)[-1/2] ↠ u(δ,k+1)` and `u(δ,k)[1/2] × ν^(-k/2) δ ↠ u(δ,k+1)`. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Classification.SpehPair

open CategoryTheory GeneralLinear PadicField.TopologicalData

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

section Products

/-- The normalized product `A × B` on the two-block shape `(a, b)`. -/
def prod {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (A : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear a F.Carrier))
    (B : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear b F.Carrier)) :
    letI := T.topology
    SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (a + b) F.Carrier) :=
  letI := T.topology
  (T.normalizedProductInductionFunctor (Shahidi.twoBlocks a b ha hb)).obj
    (Parabolic.pairSmoothFamily T A B)

variable {T}

/-- The product of two morphisms. -/
def prodMap {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {A A' : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear a F.Carrier)}
    {B B' : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear b F.Carrier)}
    (f : A ⟶ A') (g : B ⟶ B') :
    prod T ha hb A B ⟶ prod T ha hb A' B' :=
  letI := T.topology
  let φ : Parabolic.pairSmoothFamily T A B ⟶ Parabolic.pairSmoothFamily T A' B' :=
    fun i => match i with
      | 0 => f
      | 1 => g
  (T.normalizedProductInductionFunctor (Shahidi.twoBlocks a b ha hb)).map φ

theorem prodMap_surjective {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {A A' : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear a F.Carrier)}
    {B B' : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear b F.Carrier)}
    (f : A ⟶ A') (g : B ⟶ B')
    (hf : letI := T.topology; Function.Surjective (SmoothRep.hom f))
    (hg : letI := T.topology; Function.Surjective (SmoothRep.hom g)) :
    letI := T.topology
    Function.Surjective (SmoothRep.hom (prodMap ha hb f g)) := by
  let := T.topology
  apply A6ii.productMap_surjective
  intro i
  match i with
  | 0 => exact hf
  | 1 => exact hg

/-- The product of isomorphic factors. -/
def prodIso {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {A A' : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear a F.Carrier)}
    {B B' : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear b F.Carrier)}
    (e : A ≅ A') (e' : B ≅ B') :
    prod T ha hb A B ≅ prod T ha hb A' B' :=
  letI := T.topology
  let φ : Parabolic.pairSmoothFamily T A B ≅ Parabolic.pairSmoothFamily T A' B' :=
    Pi.isoMk (fun i => match i with
      | 0 => e
      | 1 => e')
  (T.normalizedProductInductionFunctor (Shahidi.twoBlocks a b ha hb)).mapIso φ

theorem nontrivial_of_isIrreducible {n : ℕ}
    {A : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    (hA : letI := T.topology; A.IsIrreducible) : Nontrivial A := by
  let := T.topology
  have : IsSimpleModule (MonoidAlgebra ℂ (GeneralLinear n F.Carrier)) A.representation.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule _).mp hA
  exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear n F.Carrier))
    A.representation.asModule

theorem prod_nontrivial {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {A : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear a F.Carrier)}
    {B : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear b F.Carrier)}
    (hA : Nontrivial A) (hB : Nontrivial B) : Nontrivial (prod T ha hb A B) := by
  exact RegularHeadExistence.nontrivial_normalizedProductInduction T _ _ (fun i =>
    match i with
    | 0 => hA
    | 1 => hB)

theorem prod_hasFiniteLength {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {A : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear a F.Carrier)}
    {B : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear b F.Carrier)}
    (hA : letI := T.topology; A.IsIrreducible) (hB : letI := T.topology; B.IsIrreducible) :
    letI := T.topology
    (prod T ha hb A B).HasFiniteLength := by
  let := T.topology
  have hirr : ∀ i, (Parabolic.pairSmoothFamily T A B i).IsIrreducible := fun i =>
    match i with
    | 0 => hA
    | 1 => hB
  exact irreducibleProductFiniteLength.{uF, max uF uV} F T (a + b) (by omega)
    (Shahidi.twoBlocks a b ha hb) (Parabolic.pairSmoothFamily T A B) hirr

end Products

section Data

variable {T}

/-- The family `(d₁, d₂)` over the two blocks `(a, b)`. -/
def pairDataFamily {a b : ℕ}
    (d₁ : T.SegmentProductDatum.{uV, uF} a) (d₂ : T.SegmentProductDatum.{uV, uF} b) :
    ∀ i : Fin 2, T.SegmentProductDatum.{uV, uF} (![a, b] i)
  | 0 => d₁
  | 1 => d₂

/-- The datum listing the segments of `d₁` followed by those of `d₂`. -/
def pairDatum {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (d₁ : T.SegmentProductDatum.{uV, uF} a) (d₂ : T.SegmentProductDatum.{uV, uF} b) :
    T.SegmentProductDatum.{uV, uF} (a + b) :=
  SegmentProductDatum.concatenate (Shahidi.twoBlocks a b ha hb) (pairDataFamily d₁ d₂)

theorem pairDatum_segments {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (d₁ : T.SegmentProductDatum.{uV, uF} a) (d₂ : T.SegmentProductDatum.{uV, uF} b) :
    List.ofFn (pairDatum ha hb d₁ d₂).segments = List.ofFn d₁.segments ++ List.ofFn d₂.segments := by
  rw [pairDatum, SegmentProductDatum.concatenate_segments, List.ofFn_succ, List.ofFn_succ,
    List.ofFn_zero]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl

theorem pairDatum_multisegment {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (d₁ : T.SegmentProductDatum.{uV, uF} a) (d₂ : T.SegmentProductDatum.{uV, uF} b) :
    (pairDatum ha hb d₁ d₂).multisegment = d₁.multisegment + d₂.multisegment := by
  unfold SegmentProductDatum.multisegment
  rw [pairDatum_segments, ← Multiset.coe_add]

theorem pairDatum_hasSegmentHeads {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {d₁ : T.SegmentProductDatum.{uV, uF} a} {d₂ : T.SegmentProductDatum.{uV, uF} b}
    (h₁ : d₁.HasSegmentHeads) (h₂ : d₂.HasSegmentHeads) :
    (pairDatum ha hb d₁ d₂).HasSegmentHeads := by
  apply A6ii.concatenate_hasSegmentHeads
  intro i
  match i with
  | 0 => exact h₁
  | 1 => exact h₂

theorem pairDatum_isPrecedenceOrdered {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {d₁ : T.SegmentProductDatum.{uV, uF} a} {d₂ : T.SegmentProductDatum.{uV, uF} b}
    (h₁ : d₁.IsPrecedenceOrdered) (h₂ : d₂.IsPrecedenceOrdered)
    (h : ∀ i j, ¬ (d₁.segments i).Precedes (d₂.segments j)) :
    (pairDatum ha hb d₁ d₂).IsPrecedenceOrdered := by
  unfold SegmentProductDatum.IsPrecedenceOrdered at h₁ h₂ ⊢
  rw [isPrecedenceOrdered_iff_list] at h₁ h₂ ⊢
  rw [pairDatum_segments, IsPrecedenceOrderedList, List.pairwise_append]
  refine ⟨h₁, h₂, ?_⟩
  intro x hx y hy
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
  exact h i j

/-- The induced representation of a pair datum is the product of the two induced
representations. -/
def pairDatumInducedIso {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (d₁ : T.SegmentProductDatum.{uV, uF} a) (d₂ : T.SegmentProductDatum.{uV, uF} b) :
    letI := T.topology
    (pairDatum ha hb d₁ d₂).induced ≅ prod T ha hb d₁.induced d₂.induced := by
  letI := T.topology
  refine SmoothRep.mkIso ((SegmentProductDatum.concatenateInducedEquiv
    (Shahidi.twoBlocks a b ha hb) (pairDataFamily d₁ d₂)).symm.trans ?_)
  exact T.normalizedProductInducedEquiv (Shahidi.twoBlocks a b ha hb) (fun i =>
    match i with
    | 0 => Representation.Equiv.refl _
    | 1 => Representation.Equiv.refl _)

/-- The one-segment datum `(Γ; A)`. -/
def singleDatum (Γ : T.Segment.{uV, uF})
    (A : letI := T.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Γ.degree F.Carrier)) :
    T.SegmentProductDatum.{uV, uF} Γ.degree where
  length := 1
  segments _ := Γ
  degree_sum := by simp
  blocks _ := A

theorem singleDatum_multisegment (Γ : T.Segment.{uV, uF})
    (A : letI := T.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Γ.degree F.Carrier)) :
    (singleDatum Γ A).multisegment = {Γ} := rfl

def singleDatumInducedIso (Γ : T.Segment.{uV, uF})
    (A : letI := T.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Γ.degree F.Carrier)) :
    letI := T.topology
    (singleDatum Γ A).induced ≅ A :=
  SegmentProductOrderedAssembly.singletonIso (singleDatum Γ A) rfl (0 : Fin 1)

end Data

end Langlands.Classification.SpehPair
