import Langlands.Covering.KazhdanPatterson.KPRankOneTameSystem
import Langlands.Representation.Unitary.DiscretePartHilbertSum

/-! # Induction with genuine discrete blocks -/
noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 300000
set_option Elab.async false
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity Langlands.Automorphic Langlands.Unramified Filter
open Langlands.Analysis
open GeneralLinear.Iwasawa (IsUniformizingElement)
open scoped Classical

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)

/-- A family realized almost everywhere by a genuine discrete summand,
allowing both its finite exceptional set and its cover data to vary. -/
def KPGenuineBlockSystem (r : ℕ) (U : Finset (Global.FinitePlace K))
    (p : {v // v ∉ U} → Eigenvalues (r+1)) : Prop :=
  KPMezoAssumptionOne n (r+1) c ∧ ∃ C : KPTraceCoverData hζ (r+1) c,
  letI := C.topology
  ∃ (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
    (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) (_hfin : IsFiniteMeasure ν)
    (X : Submodule ℂ (Lp ℂ 2 ν)), ν ≠ 0 ∧ IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X ∧
    ∃ (V : Finset (Global.FinitePlace K))
      (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
        kpNumberFieldTamePlaces (K := K) n)
      (ϖ : ∀ w : {v // v ∉ V}, (HeightOneSpectrum.adicAbv K w.val).Completionˣ),
      (∀ w : {v // v ∉ V}, IsUniformizingElement
        (ValuativeRel.valuation (HeightOneSpectrum.adicAbv K w.val).Completion) (ϖ w)) ∧
      ∀ᶠ v in cofinite, ∀ (hu : v ∉ U) (hw : v ∉ V),
        (p ⟨v,hu⟩).eulerPolynomial = (C.tameSystem V hv ϖ hν X ⟨v,hw⟩).eulerPolynomial

variable [CompactSpace (AdeleQuotient K)]

/-- A comparison for the fixed cover degree and cocycle parameter in all
ranks above one. Its corrections may involve genuine discrete blocks. -/
def KPGenuineBlockComparison : Prop :=
  ∀ (r : ℕ) (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)
    (C : KPTraceCoverData hζ (r+1) c),
  letI := C.topology
  ∀ (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
    (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν), ν ≠ 0 →
    ∀ [IsFiniteMeasure ν] (B : Set (Submodule ℂ (Lp ℂ 2 ν))),
    (∀ X ∈ B, IsIrreducibleSubrepresentation (kpL2RightAction ν hν) X) →
    B.Pairwise (fun X Y => X ⟂ Y) → (sSup B).topologicalClosure = discretePart (kpL2RightAction ν hν) →
    ∃ V₀ : Finset (Global.FinitePlace K), ∀ V : Finset (Global.FinitePlace K), V₀ ⊆ V →
    ∀ (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
        kpNumberFieldTamePlaces (K := K) n)
      (ϖ : ∀ w : {v // v ∉ V}, (HeightOneSpectrum.adicAbv K w.val).Completionˣ),
      (∀ w : {v // v ∉ V}, IsUniformizingElement
        (ValuativeRel.valuation (HeightOneSpectrum.adicAbv K w.val).Completion) (ϖ w)) →
      C.HasTameBlockComparison hr h1 (KPGenuineBlockSystem hζ c) V hv ϖ hν B

variable {hζ c}

/-- Extend a prescribed genuine summand to an orthogonal decomposition,
then restrict its uniformizers as the exceptional set grows. -/
theorem KPGenuineBlockSystem.compared (h : KPGenuineBlockComparison hζ c)
    {r : ℕ} (hr : 0 < r) {U : Finset (Global.FinitePlace K)}
    {p : {v // v ∉ U} → Eigenvalues (r+1)} (hp : KPGenuineBlockSystem hζ c r U p) :
    KPComparedTameSystem (KPGenuineBlockSystem hζ c) r U p := by
  obtain ⟨h1,C,ν,hν,hfin,X,hne,hX,V,hv,ϖ,hϖ,he⟩ := hp
  let := C.topology
  obtain ⟨B,hXB,hB,ho,hd⟩ := exists_orthogonal_irreducible_family_mem (kpL2RightAction ν hν)
    (fun g x => (kpL2RightTranslate ν hν g).norm_map x) hX.2
  obtain ⟨V₀,hV₀⟩ := h r hr h1 C ν hν hne B hB ho hd
  refine ⟨n, inferInstance, hζ, c, hr, h1, C, ν, hν, hfin, B, X, hne, hB, ho, hd, hXB, hX, ?_⟩
  intro W
  let Z := W ∪ (V₀ ∪ V)
  have hZ : V ⊆ Z := Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right
  have hZ₀ : V₀ ⊆ Z := Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right
  let j : {v // v ∉ Z} → {v // v ∉ V} := fun w => ⟨w.val, fun hw => w.property (hZ hw)⟩
  refine ⟨Z, fun w => hv (j w), fun w => ϖ (j w), Finset.subset_union_left,
    hV₀ Z hZ₀ _ _ (fun w => hϖ (j w)), ?_⟩
  filter_upwards [he] with v hv' hu hw
  exact hv' hu (fun h' => hw (hZ h'))

/-- The rank-one Hecke character calculation starts the induction. -/
theorem KPGenuineBlockComparison.induction (h : KPGenuineBlockComparison hζ c) :
    KPBlockTraceInduction (KPGenuineBlockSystem hζ c) := by
  apply kpBlockTraceInduction_of_tame
  intro r U p hp
  cases r with
  | zero =>
    obtain ⟨_,C,ν,hν,hfin,X,_,hX,V,hv,ϖ,hϖ,he⟩ := hp
    let := C.topology
    exact Or.inl (C.rankOneTameSystem_isobaric V hv ϖ hϖ hν hX U p he)
  | succ r => exact Or.inr (hp.compared h (Nat.succ_pos r))


end Langlands.KazhdanPatterson
