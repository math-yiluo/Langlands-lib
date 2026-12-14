import Langlands.Covering.KazhdanPatterson.KPMeticProductIrreducibilityReductionStatement
import Langlands.Covering.KazhdanPatterson.KPMeticSegmentRealizationProof
import Langlands.Covering.KazhdanPatterson.KPWeakLinearLiftUniquenessProof
import Langlands.Covering.KazhdanPatterson.KPUnlinkedProductIrreducibilityProof
import Langlands.Covering.KazhdanPatterson.KPTwoCuspidalProductProof
import Langlands.Covering.KazhdanPatterson.KPSegmentEssentialSquareIntegrabilityProof
import Langlands.AllFieldBZ.Representation.Classification.SegmentHeadSquareIntegrableProof
import Langlands.AllFieldBZ.Representation.Classification.IrreducibleSegmentHeadProductUnlinkedProof
import Langlands.AllFieldBZ.Representation.Induction.BlockEquivalence
import Langlands.Covering.KazhdanPatterson.KPIrreducibleMeticLocalComponentLiftReductionProof
import Langlands.Covering.KazhdanPatterson.KPInducedProductLiftProof
import Langlands.Covering.KazhdanPatterson.KPSegmentHeadCorrespondenceReduction
import Langlands.Covering.KazhdanPatterson.KPCuspidalLiftExponentReduction
import Langlands.Covering.KazhdanPatterson.KPLinearLiftUniqueness
import Langlands.Covering.KazhdanPatterson.KPHeadMaximalJacquetLiftReduction
import Langlands.Covering.KazhdanPatterson.KPJacquetTensorTransferProof

open CategoryTheory MeasureTheory
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open GeneralLinear
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open Langlands.Classification (HasScalarCharacter)
open AllFieldBZ.LocalFieldPackage.TopologicalData (Segment IsSegmentHead)
attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
private abbrev meticProductTopology (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : (AllFieldBZ.LocalFieldPackage.ofField F).TopologicalData :=
  LocalFieldData.ofInstances F
local notation "T₀" => meticProductTopology F

private theorem unlinked_ordinary {r : ℕ} (B : BlockShape r)
    {V : Fin B.length → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ (GeneralLinear (B.size i) F) (V i))
    (hi : ((T₀).normalizedProductInduced B ρ).IsIrreducible)
    (Δ : Fin B.length → Segment.{0,0} T₀) (h : ∀ i, B.size i = (Δ i).degree)
    (σ : ∀ i, SmoothRep.{0,0,0} ℂ (GeneralLinear (Δ i).degree F))
    (hσ : ∀ i, IsSegmentHead T₀ (Δ i) (σ i))
    (he : ∀ i, Nonempty ((ρ i).Equiv ((σ i).representation.comp (reindex (finCongr (h i))).toMonoidHom))) :
    ∀ i j, ¬ (Δ i).IsLinked (Δ j) := by
  rcases B with ⟨k, size, pos, total⟩
  change Fin k → Segment.{0,0} T₀ at Δ
  have heq : size = fun i => (Δ i).degree := funext h
  subst size
  let d : (T₀).SegmentProductDatum.{0,0} r := ⟨k, Δ, total, σ⟩
  let e (i : Fin k) : (ρ i).Equiv (σ i).representation := by
    have e' := (he i).some
    rw [reindex_finCongr_rfl] at e'
    exact e'
  have ep := (T₀).normalizedProductInducedEquiv (⟨k, fun i => (Δ i).degree, pos, total⟩ : BlockShape r) (σ := ρ)
    (τ := fun i => (σ i).representation) e
  exact AllFieldBZ.Classification.irreducibleSegmentHeadProductUnlinked F r d hσ
    ((CentralEigenspaceSplitting.isIrreducible_iff_of_equiv ep).mp hi)

section General
variable (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
local notation "G" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

private theorem exists_of_heq {X C : Type*} (p : C → X → Prop) (x : X)
    (h : ∃ c y, HEq y x ∧ p c y) : ∃ c, p c x := by
  obtain ⟨c, y, he, hy⟩ := h
  exact ⟨c, eq_of_heq he ▸ hy⟩

omit [NeZero n] in
private theorem covered_cosocle {r : ℕ} (B : BlockShape r) (hB : 0 < B.length)
    (πt : ∀ i, KPGenuineSmoothRep.{0,0} (G (B.size i)) (D (B.size i)).topology ε)
    (ω : Subgroup.center (G r).Extension →* ℂˣ)
    (P : KPGenuineSmoothRep.{0,0} (G r) (D r).topology ε)
    (hind : IsKPInducedProduct hn hA K H c D ε B hB πt ω P)
    (Δ : Fin B.length → Segment.{0,0} T₀)
    (A : Fin B.length → KPCuspidalSegment.{0,0} hn hA K H c D ε)
    (hm : ∀ i, KPMeticSegmentMatch hn hA K H c D ε (πt i) (Δ i) (A i))
    (hu : ∀ i j, i ≠ j → ¬ (A i).IsWeaklyLinked (A j)) :
    ∃ d : KPMultisegmentOrdering.{0,0} hn hA K H c D ε r,
      (∀ i j, i ≠ j → ¬ (d.segments i).IsWeaklyLinked (d.segments j)) ∧ d.IsCosocleProduct ω P := by
  rcases B with ⟨k, size, pos, total⟩
  change Fin k → KPCuspidalSegment.{0,0} hn hA K H c D ε at A
  have heq : size = fun i => (A i).val.degree := funext fun i => (hm i).1.symm
  subst size
  let d : KPMultisegmentOrdering.{0,0} hn hA K H c D ε r := ⟨k, A, total⟩
  have hh (i : Fin k) : ∃ χ, IsKPSegmentHead hn hA K H c D ε (A i).val χ (πt i) := by
    exact exists_of_heq (IsKPSegmentHead hn hA K H c D ε (A i).val) (πt i) (hm i).2.2.1
  exact ⟨d, hu, Or.inl ⟨hB, πt, hh, hind.choose, hind.choose_spec.choose,
    hind.choose_spec.choose_spec.1, ⟨hind.choose_spec.choose_spec.2.some.symm⟩⟩⟩

end General

/-- Irreducibility passes to the matching genuine product because weak linkage
would force ordinary linkage of two segment heads in the given linear product. -/
theorem kpMeticProductIrreducibilityReduction : KPMeticProductIrreducibilityReductionStatement := by
  intro hm hcorr hexp F _ _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G D ε T r _ B hB πt V _ _ ρ ω P W _ _ π
    hρ ht hind he hi
  have hGL := AllFieldBZ.segmentHeadSquareIntegrable
  have hu := kpWeakLinearLiftUniqueness
  have hmodel (i : Fin B.length) := (hGL F).1 (B.size i) (B.positive i) (V i) (ρ i)
    (hρ i).choose_spec.1 (hρ i).choose_spec.2.1
  let Δ := fun i => (hmodel i).choose
  let h := fun i => (hmodel i).choose_spec.choose
  let σ := fun i => (hmodel i).choose_spec.choose_spec.choose
  have hσ := fun i => (hmodel i).choose_spec.choose_spec.choose_spec.1
  have heσ := fun i => (hmodel i).choose_spec.choose_spec.choose_spec.2
  have hprod := (CentralEigenspaceSplitting.isIrreducible_iff_of_equiv he.some).mp hi
  have hlin := unlinked_ordinary B ρ hprod Δ h σ hσ heσ
  have hmatch (i : Fin B.length) := kpMeticSegmentRealization hGL hm hu hcorr hexp
    kpTwoCuspidalProduct kpSegmentEssentialSquareIntegrability F n hζ hn hA H hH c hc ψ hψ D ε
    (B.size i) (πt i) ⟨(ht i).1, (ht i).2.1⟩ (V i) (ρ i) (hρ i).choose
    (hρ i).choose_spec.1 (hρ i).choose_spec.2.1 (hρ i).choose_spec.2.2.1 (hρ i).choose_spec.2.2.2
    (ht i).2.2 (Δ i) (h i) (σ i) (hσ i) (heσ i).some
  let A := fun i => (hmatch i).choose
  have ha (i : Fin B.length) : KPMeticSegmentMatch hn hA K H c D ε (πt i) (Δ i) (A i) :=
    (hmatch i).choose_spec
  have hw (i j : Fin B.length) (_ : i ≠ j) : ¬ (A i).IsWeaklyLinked (A j) := by
    intro hij
    have hx := (ha i).2.2.2
    have hy := (ha j).2.2.2
    apply hlin i j
    rw [hx.choose_spec.1, hy.choose_spec.1]
    exact isLinked_expand_of_weaklyLinked hζ H hH hn hA c hc ψ hψ D ε hu hGL
      (A i) (A j) (ha i).2.1 (ha j).2.1 hx.choose hy.choose hx.choose_spec.2 hy.choose_spec.2 hij
  have hd := covered_cosocle hn hA K H c D ε B hB πt ω P hind Δ A ha hw
  exact kpUnlinkedProductIrreducibility F n hζ hn hA H hH c hc ψ hψ D ε r hd.choose
    hd.choose_spec.1 ω P (Or.inr hd.choose_spec.2)

/-- Jacquet transfer supplies the maximal Jacquet input for both segment formulas. -/
theorem kpMeticProductIrreducibility_of_correspondence
    (hm : KPMetaplecticCorrespondenceStatement) : KPMeticProductIrreducibilityStatement := by
  have hGL := AllFieldBZ.segmentHeadSquareIntegrable
  have hJac := kpHeadMaximalJacquetLift_of_transfer hGL kpJacquetTensorTransfer
  have he := kpCuspidalLiftExponentReduction hm hGL hJac
  have hc := kpSegmentHeadCorrespondence_of_inputs hm kpLinearLiftUniqueness hJac he hGL
  exact kpMeticProductIrreducibilityReduction hm hc he

/-- Combine the product comparison with compatibility of lifting and induction. -/
theorem kpIrreducibleMeticLocalComponentLift_of_correspondence
    (hm : KPMetaplecticCorrespondenceStatement) : KPIrreducibleMeticLocalComponentLiftStatement :=
  kpIrreducibleMeticLocalComponentLiftReduction hm
    (kpMeticProductIrreducibility_of_correspondence hm) kpInducedProductLift

end Langlands.KazhdanPatterson
