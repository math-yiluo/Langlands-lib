import Langlands.Covering.KazhdanPatterson.KPLeviGenuineSlices

/-! # Proper Levi parameters from a model on block quotients -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global GeneralLinear NumberField IsDedekindDomain KTheory
open Covering.GenuineAutomorphic Filter GlobalClassFieldTheory.Reciprocity Langlands.Unramified
open GeneralLinear.Iwasawa (IsUniformizingElement)
open CompletionPadic PadicField.TopologicalData
open NormalizedTwoCocycle.Extension (inl)
open scoped _root_.InnerProductSpace
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r k : ℕ} {c : ℤ}
  {R : Type} [NormedAddCommGroup R] [InnerProductSpace ℂ R]
local notation "P" Y:arg => kpNumberFieldAdelicProjection (KPTraceCoverData.datum Y)

namespace KPTraceCoverData
variable (C : KPTraceCoverData hζ r c) (B : BlockShape r)
local notation "A" => coveredBlockPowerSubgroup (P C) B n
local notation "ι" => inl C.datum.cocycle
local notation "hι" => kpNumberFieldAdelicProjection_inl C.datum

/-- Forget the determinant-power condition in each block. -/
def powerBlockTuple : (∀ i, (A) i) →* ∀ i, coveredBlock (P C) B i :=
  MonoidHom.pi fun i => ((A) i).subtype.comp (Pi.evalMonoidHom _ i)

theorem coefficient_powerBlockTuple (i : Fin B.length) (a : rootsOfUnity n K) :
    ∃ p, C.powerBlockTuple B p = Pi.mulSingle i (coveredBlockCoefficient (P C) B ι hι i a) ∧
      C.powerBlockProduct B p = coveredLeviCoefficient (P C) B ι hι a := by
  let x := coveredBlockCoefficient (P C) B ι hι i a
  have hx : x ∈ (A) i := by
    change ∃ b : Ideles K, b ^ n = determinant (coveredBlockProjection (P C) B i x)
    refine ⟨1,?_⟩
    rw [one_pow, show coveredBlockProjection (P C) B i x = 1 from
      coveredBlockProjection_coveredBlockCoefficient _ _ _ _ _ _, map_one]
  refine ⟨Pi.mulSingle i ⟨x,hx⟩, ?_, ?_⟩
  · funext j
    change (Pi.mulSingle (M := fun j => (A) j) i ⟨x,hx⟩ j).val = Pi.mulSingle (M := fun j => coveredBlock (P C) B j) i x j
    by_cases h : j = i
    · subst j; simp only [Pi.mulSingle_eq_same]
    rw [Pi.mulSingle_eq_of_ne h,Pi.mulSingle_eq_of_ne h]
    rfl
  · rw [powerBlockProduct_mulSingle]
    rfl

/-- An invariant Levi subspace has a bounded map to the product L² space
intertwining all power blocks, with at least one nonzero image with discrete slices. -/
def HasBlockSliceModel (ξ : Representation ℂ (coveredLevi (P C) B) R) (Z : Submodule ℂ R) : Prop :=
  letI := C.topology
  letI := C.datum.adelicTopology
  letI : ∀ i, MeasurableSpace (LeftCosetSpace (C.coveredBlockAutomorphicSubgroup B i)) := fun _ => borel _
  ∃ (hZ : ∀ g x, x ∈ Z → ξ g x ∈ Z)
    (D : ∀ i, BlockQuotientMeasure (C.coveredBlockAutomorphicSubgroup B i))
    (J : Z →L[ℂ] Lp ℂ 2 (Measure.pi fun i => (D i).ν)),
    (∀ p (z : Z), J ⟨ξ (C.powerBlockProduct B p) z, hZ _ _ z.property⟩ =
      BlockQuotientMeasure.translate D (C.powerBlockTuple B p) (J z)) ∧
    ∃ z : Z, HasDiscreteBlockSlices (fun i => blockQuotientL2Action (D i).ν (D i).hν) (J z) ∧ J z ≠ 0

variable {C B} {ξ : Representation ℂ (coveredLevi (kpNumberFieldAdelicProjection C.datum) B) R}
  {Z : Submodule ℂ R}

/-- The coefficient group acts in each power block separately, so genuine
Levi vectors yield genuine irreducible blocks. -/
theorem HasBlockSliceModel.globalBlockMap [CompleteSpace Z] (h : C.HasBlockSliceModel B ξ Z)
    (hk : 0 < B.length) (hu : ∀ g x y, ⟪ξ g x, ξ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hg : ∀ a, ∀ z ∈ Z, ξ (coveredLeviCoefficient (P C) B ι hι a) z = (C.ε.val a : ℂ) • z) :
    ∃ S, C.HasGlobalBlockMap B S ξ Z := by
  let := C.topology
  let := C.datum.adelicTopology
  let : ∀ i, MeasurableSpace (LeftCosetSpace (C.coveredBlockAutomorphicSubgroup B i)) := fun _ => borel _
  obtain ⟨hZ,D,J,he,z,hs,hne⟩ := h
  refine BlockQuotientMeasure.genuineBlockMap D hk (coveredBlockCoefficient (P C) B ι hι)
    C.ε.val (C.powerBlockProduct B) (C.powerBlockTuple B) ?_ ?_ (fun p => hu _) hZ J he hs hne
  · intro i a
    apply Subgroup.mem_center_iff.mpr
    intro x
    exact Subtype.ext (Subtype.ext (Subgroup.mem_center_iff.mp (C.datum.cocycle.inl_mem_center a) x.val.val))
  · intro i a
    obtain ⟨p,hp,hp'⟩ := C.coefficient_powerBlockTuple B i a
    exact ⟨p,hp,by rw [hp']; exact hg a⟩

end KPTraceCoverData

variable {C : KPTraceCoverData hζ (r+1) c} {l : Fin k → ℕ} {hs : ∑ i, (l i + 1) = r+1}
  {ξ : Representation ℂ (coveredLevi (kpNumberFieldAdelicProjection C.datum) (kpLeviShape l hs)) R}
  {Z : Submodule ℂ R} {V : Finset (Global.FinitePlace K)} {u : {v // v ∉ V} → Eigenvalues (r+1)}

/-- The proper Levi criterion using discrete slices on block quotients. -/
theorem KPLeviParameter.of_blockSliceModel [CompactSpace (AdeleQuotient K)] [CompleteSpace Z]
    (h1 : KPMezoAssumptionOne n (r+1) c) (hk : 1 < k)
    (e : ∀ w : Global.FinitePlace K, FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
    (he : ∀ w, Continuous (e w) ∧ Continuous (e w).symm)
    (h : C.HasBlockSliceModel (kpLeviShape l hs) ξ Z)
    (hu : ∀ g x y, ⟪ξ g x, ξ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hg : ∀ a, ∀ z ∈ Z, ξ (coveredLeviCoefficient (P C) (kpLeviShape l hs)
      (inl C.datum.cocycle) (kpNumberFieldAdelicProjection_inl C.datum) a) z = (C.ε.val a : ℂ) • z)
    (hl : ∀ᶠ v : Global.FinitePlace K in cofinite, ∀ hvV : v ∉ V,
      ∀ (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
        {ϖ : (HeightOneSpectrum.adicAbv K v).Completionˣ},
        IsUniformizingElement (ValuativeRel.valuation (HeightOneSpectrum.adicAbv K v).Completion) ϖ →
          C.HasLocalizedInduction v hv (kpLeviShape l hs) ξ Z ϖ (u ⟨v,hvV⟩)) :
    KPLeviParameter (V := V) (KPGenuineBlockSystem hζ c) u := by
  obtain ⟨S,hS⟩ := h.globalBlockMap (lt_trans Nat.zero_lt_one hk) hu hg
  exact KPLeviParameter.of_adelicInduction h1 hk e he hS hl

end Langlands.KazhdanPatterson
