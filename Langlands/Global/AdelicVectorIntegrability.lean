import Langlands.Global.AdelicCoordinateExhaustion
import Langlands.Global.RankinSelberg.RectangleTateCore
import Langlands.Global.AdelesLocallyCompactProof

/-! # Integrability of products of local functions on adelic vectors

For a number field `F`, a finite type `ι`, a finite set `S` of finite places and an additive Haar
measure `μ` on `𝔸_F`, a product `∏_v h_v(x_v) ∏_w h_w(x_w) ∏_(v ∈ S) h_v(x_v)` of local functions
of the real, complex and `S`-adic coordinates of `x ∈ 𝔸_F^ι` is integrable for `μ^ι` on the
vectors whose entries are integral at every finite place outside `S`, as soon as each local
function is integrable for a product of local Haar measures.

The proof identifies `𝔸_F^ι` with the row matrices `M_(1,|ι|)(𝔸_F)` and uses the coordinates
`RankinSelbergGlobal.RectangleTate.theta` of adelic rectangular matrices: by uniqueness of Haar
measure the image of `μ^ι` is a constant multiple of `RankinSelbergGlobal.RectangleTate.productMeasure`,
for which the product of the local functions, cut off by integrality outside `S`, is integrable
by Fubini's theorem.
-/

noncomputable section

universe u

open NumberField MeasureTheory Set
open scoped ENNReal NNReal

namespace Langlands.Global.AdelicVectorIntegrability

open Langlands.Global Langlands.Global.RankinSelbergGlobal.RectangleTate

variable (F : Type u) [Field F] [NumberField F]

/-! ### Local instances -/

local instance completionMeasurableSpace (v : FinitePlace F) :
    MeasurableSpace (FiniteCompletion F v) := borel _

local instance completionBorelSpace (v : FinitePlace F) :
    BorelSpace (FiniteCompletion F v) := ⟨rfl⟩

local instance completionSecondCountable (v : FinitePlace F) :
    SecondCountableTopology (FiniteCompletion F v) :=
  finiteCompletion_secondCountableTopology F v

local instance completionLocallyCompact (v : FinitePlace F) :
    LocallyCompactSpace (FiniteCompletion F v) :=
  (isCompact_adicCompletionIntegers F v).locallyCompactSpace_of_mem_nhds_of_addGroup
    ((Valued.isOpen_valuationSubring _).mem_nhds (v.adicCompletionIntegers F).zero_mem)

local instance integersCompact (v : FinitePlace F) :
    CompactSpace (v.adicCompletionIntegers F) :=
  isCompact_iff_compactSpace.mp (isCompact_adicCompletionIntegers F v)

local instance adelesMeasurableSpace : MeasurableSpace (Adeles F) := borel _

local instance adelesBorelSpace : BorelSpace (Adeles F) := ⟨rfl⟩

local instance adelesSecondCountable : SecondCountableTopology (Adeles F) :=
  adeles_secondCountableTopology F

local instance adelesLocallyCompact : LocallyCompactSpace (Adeles F) :=
  adeles_locallyCompactSpace F

variable (S : Finset (FinitePlace F))

local instance offOpen : Fact (∀ v : {v : FinitePlace F // v ∉ S},
    IsOpen (v.1.adicCompletionIntegers F : Set (FiniteCompletion F v.1))) :=
  ⟨fun _ => Valued.isOpen_valuationSubring _⟩

local instance offMeasurableSpace : MeasurableSpace (OffAdeles F S) := borel _

local instance offBorelSpace : BorelSpace (OffAdeles F S) := ⟨rfl⟩

local instance offSecondCountable : SecondCountableTopology (OffAdeles F S) := by
  have := finitePlace_countable F
  exact restrictedProduct_secondCountableTopology _ _ fun _ => Valued.isOpen_valuationSubring _

variable (k m : ℕ)

local instance realPartSC : SecondCountableTopology (RealPart F k m) := inferInstance
local instance realPartBorel : BorelSpace (RealPart F k m) := inferInstance
local instance complexPartSC : SecondCountableTopology (ComplexPart F k m) := inferInstance
local instance complexPartBorel : BorelSpace (ComplexPart F k m) := inferInstance
local instance localPartSC : SecondCountableTopology (LocalPart F S k m) := inferInstance
local instance localPartBorel : BorelSpace (LocalPart F S k m) := inferInstance
local instance offPartSC : SecondCountableTopology (OffPart F S k m) := inferInstance
local instance offPartBorel : BorelSpace (OffPart F S k m) := inferInstance
local instance archSC : SecondCountableTopology (RealPart F k m × ComplexPart F k m) :=
  inferInstance
local instance archBorel : BorelSpace (RealPart F k m × ComplexPart F k m) := Prod.borelSpace
local instance semiSC :
    SecondCountableTopology ((RealPart F k m × ComplexPart F k m) × LocalPart F S k m) :=
  inferInstance
local instance semiBorel :
    BorelSpace ((RealPart F k m × ComplexPart F k m) × LocalPart F S k m) := Prod.borelSpace
local instance tateSC : SecondCountableTopology (TateSpace F S k m) := inferInstance
local instance tateBorel : BorelSpace (TateSpace F S k m) := Prod.borelSpace
local instance tateLC : LocallyCompactSpace (TateSpace F S k m) := inferInstance
local instance completionMeasurableAdd (v : FinitePlace F) :
    MeasurableAdd (FiniteCompletion F v) := ContinuousAdd.measurableAdd
local instance realPartMeasurableAdd : MeasurableAdd (RealPart F k m) := inferInstance
local instance complexPartMeasurableAdd : MeasurableAdd (ComplexPart F k m) := inferInstance
local instance localPartMeasurableAdd : MeasurableAdd (LocalPart F S k m) := inferInstance
local instance offPartMeasurableAdd : MeasurableAdd (OffPart F S k m) := inferInstance
local instance archMeasurableAdd : MeasurableAdd (RealPart F k m × ComplexPart F k m) :=
  inferInstance
local instance semiContinuousAdd :
    ContinuousAdd ((RealPart F k m × ComplexPart F k m) × LocalPart F S k m) := inferInstance
local instance semiMeasurableAdd :
    MeasurableAdd ((RealPart F k m × ComplexPart F k m) × LocalPart F S k m) :=
  ContinuousAdd.measurableAdd
local instance adelesMeasurableAdd : MeasurableAdd (Adeles F) := ContinuousAdd.measurableAdd

open scoped Classical

variable {F S}

/-! ### Coordinates of adelic vectors -/

section Coordinates

variable {ι : Type*}

/-- The coordinates `x_v ∈ ℝ^ι` of an adelic vector at the real place `v`, through the mixed
coordinates of the infinite adeles. -/
def realCoordinates (v : {v : InfinitePlace F // v.IsReal}) (x : ι → Adeles F) : ι → ℝ :=
  fun i => (InfiniteAdeleRing.ringEquiv_mixedSpace F (x i).1).1 v

/-- The coordinates `x_w ∈ ℂ^ι` of an adelic vector at the complex place `w`, through the mixed
coordinates of the infinite adeles. -/
def complexCoordinates (w : {v : InfinitePlace F // v.IsComplex}) (x : ι → Adeles F) : ι → ℂ :=
  fun i => (InfiniteAdeleRing.ringEquiv_mixedSpace F (x i).1).2 w

end Coordinates

/-! ### Row matrices -/

section Row

variable {ι : Type*} [Fintype ι]

variable (F ι) in
/-- The identification of `𝔸_F^ι` with the row matrices `M_(1,|ι|)(𝔸_F)` through
`Fintype.equivFin ι`. -/
def rowEquiv : (ι → Adeles F) ≃ₜ+ Matrix (Fin 1) (Fin (Fintype.card ι)) (Adeles F) where
  toFun x := Matrix.of fun _ j => x ((Fintype.equivFin ι).symm j)
  invFun M i := M 0 (Fintype.equivFin ι i)
  left_inv x := by
    funext i
    simp
  right_inv M := by
    ext i j
    fin_cases i
    simp
  map_add' _ _ := rfl
  continuous_toFun := continuous_matrix fun _ j => continuous_apply _
  continuous_invFun := continuous_pi fun _ => continuous_id.matrix_elem 0 _

/-- A function of `β^ι` integrable for `ν^ι` stays integrable after composition with the
identification of row matrices `β^(1 × |ι|)` with `β^ι`. -/
theorem integrable_row {β : Type*} [MeasurableSpace β] (ν : Measure β) [SigmaFinite ν]
    (h : (ι → β) → ℂ) (hh : Integrable h (Measure.pi fun _ : ι => ν)) :
    Integrable (fun M : Fin 1 → Fin (Fintype.card ι) → β =>
        h fun i => M 0 (Fintype.equivFin ι i))
      (Measure.pi fun _ : Fin 1 => Measure.pi fun _ : Fin (Fintype.card ι) => ν) := by
  have e1 := measurePreserving_funUnique (Measure.pi fun _ : Fin (Fintype.card ι) => ν) (Fin 1)
  have e2 := measurePreserving_piCongrLeft (fun _ : ι => ν) (Fintype.equivFin ι).symm
  have h2 : Integrable (h ∘ MeasurableEquiv.piCongrLeft (fun _ : ι => β)
      (Fintype.equivFin ι).symm) (Measure.pi fun _ : Fin (Fintype.card ι) => ν) :=
    (e2.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hh
  have h1 := (e1.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr h2
  refine h1.congr (Filter.Eventually.of_forall fun M => ?_)
  simp only [Function.comp_apply, MeasurableEquiv.coe_piCongrLeft, MeasurableEquiv.funUnique_apply]
  congr 1
  funext i
  rw [Equiv.piCongrLeft_apply]
  simp

end Row

/-! ### Integrability -/

section Integrability

variable {ι : Type*} [Fintype ι]
variable (μR : {v : InfinitePlace F // v.IsReal} → Measure ℝ)
  (μC : {v : InfinitePlace F // v.IsComplex} → Measure ℂ)
  (ν : ∀ v : S, Measure (FiniteCompletion F v.1))
  [∀ v, (μR v).IsAddHaarMeasure] [∀ w, (μC w).IsAddHaarMeasure] [∀ v, (ν v).IsAddHaarMeasure]

omit [∀ v, (μR v).IsAddHaarMeasure] [∀ w, (μC w).IsAddHaarMeasure]
  [∀ v, (ν v).IsAddHaarMeasure] in
/-- The product of integrable local functions, cut off by integrality outside `S`, is integrable
for the product measure on the coordinate space. -/
theorem integrable_tensor [∀ v, SigmaFinite (μR v)] [∀ w, SigmaFinite (μC w)]
    [∀ v, SigmaFinite (ν v)]
    (hR : {v : InfinitePlace F // v.IsReal} → Matrix (Fin k) (Fin m) ℝ → ℂ)
    (hC : {v : InfinitePlace F // v.IsComplex} → Matrix (Fin k) (Fin m) ℂ → ℂ)
    (hS : ∀ v : S, Matrix (Fin k) (Fin m) (FiniteCompletion F v.1) → ℂ)
    (iR : ∀ v, Integrable (hR v) (Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin m => μR v))
    (iC : ∀ w, Integrable (hC w) (Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin m => μC w))
    (iS : ∀ v, Integrable (hS v) (Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin m => ν v)) :
    Integrable (tensor hR hC hS) (productMeasure μR μC ν) := by
  have jR := Integrable.fintype_prod_dep (f := fun v (y : Fin k → Fin m → ℝ) => hR v y) iR
  have jC := Integrable.fintype_prod_dep (f := fun w (y : Fin k → Fin m → ℂ) => hC w y) iC
  have jS := Integrable.fintype_prod_dep
    (f := fun (v : S) (y : Fin k → Fin m → FiniteCompletion F v.1) => hS v y) iS
  have jO : Integrable ((offSet F S k m).indicator fun _ => (1 : ℂ)) (offMeasure F S k m) := by
    refine (integrable_indicator_iff (measurableSet_offSet F S k m)).mpr ?_
    exact integrableOn_const (by rw [offMeasure_offSet]; exact ENNReal.one_ne_top)
  exact ((jR.mul_prod jC).mul_prod jS).mul_prod jO

variable (S ι) in
/-- The coordinates of an adelic vector: the coordinates `RankinSelbergGlobal.RectangleTate.theta`
of the corresponding row matrix. -/
def vectorTheta : (ι → Adeles F) ≃ₜ+ TateSpace F S 1 (Fintype.card ι) :=
  (rowEquiv F ι).trans (theta F S 1 (Fintype.card ι))

omit [Fintype ι] in
theorem row_apply_equivFin [Fintype ι] {β : Type*} (g : ι → β) :
    (fun i => (fun (_ : Fin 1) (j : Fin (Fintype.card ι)) => g ((Fintype.equivFin ι).symm j)) 0
      (Fintype.equivFin ι i)) = g := by
  funext i
  simp

theorem vectorTheta_real (x : ι → Adeles F) (v : {v : InfinitePlace F // v.IsReal}) :
    (vectorTheta S ι x).1.1.1 v =
      fun _ j => realCoordinates v x ((Fintype.equivFin ι).symm j) := rfl

theorem vectorTheta_complex (x : ι → Adeles F) (w : {v : InfinitePlace F // v.IsComplex}) :
    (vectorTheta S ι x).1.1.2 w =
      fun _ j => complexCoordinates w x ((Fintype.equivFin ι).symm j) := rfl

theorem vectorTheta_local (x : ι → Adeles F) (v : S) :
    (vectorTheta S ι x).1.2 v =
      fun _ j => AdelicCoordinateExhaustion.component v.1 x ((Fintype.equivFin ι).symm j) := rfl

theorem mem_integralOutside_iff (x : ι → Adeles F) :
    x ∈ AdelicCoordinateExhaustion.integralOutside ι S ↔ (vectorTheta S ι x).2 ∈ offSet F S 1 (Fintype.card ι) := by
  rw [mem_offSet]
  constructor
  · intro h _ j v
    exact h v.1 v.2 _
  · intro h v hv i
    have := h 0 (Fintype.equivFin ι i) ⟨v, hv⟩
    change finiteProjection F v
      (x ((Fintype.equivFin ι).symm (Fintype.equivFin ι i))) ∈ _ at this
    simpa using this

/-- **Integrability of products of local functions.** For an additive Haar measure `μ` on `𝔸_F`
and local functions `h_v` on `ℝ^ι` (real `v`), `ℂ^ι` (complex `v`) and `F_v^ι` (`v ∈ S`), each
integrable for the product of copies of a Haar measure on the local field, the function
`x ↦ ∏_v h_v(x_v)` of `x ∈ 𝔸_F^ι` is integrable for `μ^ι` on the vectors whose entries are
integral at every finite place outside `S`. -/
theorem integrableOn_prod_local (μ : Measure (Adeles F)) [μ.IsAddHaarMeasure]
    (hR : {v : InfinitePlace F // v.IsReal} → (ι → ℝ) → ℂ)
    (hC : {v : InfinitePlace F // v.IsComplex} → (ι → ℂ) → ℂ)
    (hS : ∀ v : S, (ι → FiniteCompletion F v.1) → ℂ)
    (iR : ∀ v, Integrable (hR v) (Measure.pi fun _ => μR v))
    (iC : ∀ w, Integrable (hC w) (Measure.pi fun _ => μC w))
    (iS : ∀ v, Integrable (hS v) (Measure.pi fun _ => ν v)) :
    IntegrableOn (fun x : ι → Adeles F => (∏ v, hR v (realCoordinates v x)) *
        (∏ w, hC w (complexCoordinates w x)) * ∏ v : S, hS v (AdelicCoordinateExhaustion.component v.1 x))
      (AdelicCoordinateExhaustion.integralOutside ι S) (Measure.pi fun _ : ι => μ) := by
  set e := Fintype.equivFin ι
  set T := vectorTheta S ι
  set hR' : {v : InfinitePlace F // v.IsReal} → Matrix (Fin 1) (Fin (Fintype.card ι)) ℝ → ℂ :=
    fun v M => hR v fun i => M 0 (e i) with hR'_def
  set hC' : {v : InfinitePlace F // v.IsComplex} → Matrix (Fin 1) (Fin (Fintype.card ι)) ℂ → ℂ :=
    fun w M => hC w fun i => M 0 (e i) with hC'_def
  set hS' : ∀ v : S, Matrix (Fin 1) (Fin (Fintype.card ι)) (FiniteCompletion F v.1) → ℂ :=
    fun v M => hS v fun i => M 0 (e i) with hS'_def
  have hT := integrable_tensor 1 (Fintype.card ι) μR μC ν hR' hC' hS'
    (fun v => integrable_row (μR v) (hR v) (iR v))
    (fun w => integrable_row (μC w) (hC w) (iC w))
    (fun v => integrable_row (ν v) (hS v) (iS v))
  have hHaar : (Measure.map T (Measure.pi fun _ : ι => μ)).IsAddHaarMeasure :=
    T.toAddEquiv.isAddHaarMeasure_map _ T.continuous T.symm.continuous
  have hmap : Measure.map T (Measure.pi fun _ : ι => μ) =
      Measure.addHaarScalarFactor (Measure.map T (Measure.pi fun _ : ι => μ))
        (productMeasure μR μC ν) • productMeasure μR μC ν :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have hemb : MeasurableEmbedding T := T.toHomeomorph.measurableEmbedding
  have h1 : Integrable (tensor hR' hC' hS') (Measure.map T (Measure.pi fun _ : ι => μ)) := by
    rw [hmap]
    exact hT.smul_measure_nnreal
  have h2 := hemb.integrable_map_iff.mp h1
  rw [← integrable_indicator_iff (AdelicCoordinateExhaustion.measurableSet_integralOutside _)]
  refine h2.congr (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ AdelicCoordinateExhaustion.integralOutside ι S
  · rw [Set.indicator_of_mem hx]
    have h' := (mem_integralOutside_iff x).mp hx
    simp only [Function.comp_apply, tensor, hR'_def, hC'_def, hS'_def, T, vectorTheta_real,
      vectorTheta_complex, vectorTheta_local, e, row_apply_equivFin]
    rw [Set.indicator_of_mem h', mul_one]
  · rw [Set.indicator_of_notMem hx]
    have h' : (T x).2 ∉ offSet F S 1 (Fintype.card ι) := fun h => hx ((mem_integralOutside_iff x).mpr h)
    simp only [Function.comp_apply, tensor, Set.indicator_of_notMem h', mul_zero]

end Integrability

end Langlands.Global.AdelicVectorIntegrability
