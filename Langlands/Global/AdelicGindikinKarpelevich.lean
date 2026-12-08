import Langlands.Global.RankinSelberg.DualWhittakerCore.DualCuspidal
import Langlands.Global.AdelicVectorIntegrability
import Langlands.Global.IwasawaWeightPlaceFactorization
import Langlands.Global.AdelicGLStandardCompact
import Langlands.Covering.GenuineBorelConstantTerm
import Langlands.Covering.GenuineBorelColumnLift

/-! # Adelic Gindikin–Karpelevich convergence on the integral-outside-`S` coordinates

For a permutation `w` of `Fin (m + 1)` and adelic coordinates `Y` at the positions
`permutationInversions (m + 1) w⁻¹`, let `n(Y)` be the upper unitriangular matrix with the entries
`Y` at these positions, and `P_w⁻¹ n(Y)` its product with the inverse permutation matrix. If the
exponent `s` satisfies `s_i − s_j > j − i` whenever `i < j` and `w j < w i`, the positive Iwasawa
weight `Y ↦ iwasawaWeight F (m + 1) s (P_w⁻¹ n(Y))` is integrable, for the product of copies of
any additive Haar measure on `𝔸_F`, on the coordinates `Y` that are integral at every finite place
outside a finite set `S`.

On that set the weight is the product of the archimedean spherical weights and of the finite
weights at the places of `S`, each evaluated at the local component `P_w⁻¹ n(Y_v)`; each local
factor is integrable by the local Gindikin–Karpelevich convergence, and a product of integrable
local functions is integrable on the integral-outside-`S` adelic vectors.
-/

noncomputable section

open MeasureTheory NumberField Set
open scoped BigOperators

namespace Langlands.Global.AdelicGindikinKarpelevich

open Langlands.GeneralLinear Langlands.Global Langlands.Global.PrimitiveAdelicHeight
open Langlands.Global.AdelicVectorIntegrability Langlands.Global.FiniteCompletionSphericalWeight
open Langlands.Global.IwasawaWeightPlaceFactorization
open Langlands.Global.ArchimedeanSphericalWeightIntegrability
open Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet
open Langlands.NormalizedIntertwining.Archimedean.SphericalWeight
open Langlands.Covering.GenuineAutomorphic

universe u

/-! ### Reindexing a product measure -/

/-- Integrability for a product of copies of a measure is preserved by reindexing the factors. -/
theorem integrable_comp_reindex {α κ ι : Type*} [Fintype κ] [Fintype ι] [MeasurableSpace α]
    (ρ : Measure α) [SigmaFinite ρ] (e : κ ≃ ι) {g : (κ → α) → ℂ}
    (hg : Integrable g (Measure.pi fun _ => ρ)) :
    Integrable (fun x : ι → α => g fun k => x (e k)) (Measure.pi fun _ => ρ) := by
  have h := measurePreserving_piCongrLeft (fun _ : ι => ρ) e
  refine (h.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mp ?_
  have hX : ∀ X : κ → α, (fun k => MeasurableEquiv.piCongrLeft (fun _ => α) e X (e k)) = X :=
    fun X => funext fun k => MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι => α) e X k
  refine hg.congr (Filter.Eventually.of_forall fun X => ?_)
  simp only [Function.comp_apply, hX]

/-! ### Upper unitriangular matrices with prescribed entries -/

section Entries

variable {R : Type*} [CommRing R] {r : ℕ}

theorem borelMatrixUpperUnipotent_entry (X : Matrix (Fin r) (Fin r) R) (i j : Fin r) :
    (borelMatrixUpperUnipotent X).val.val i j = if i < j then X i j else if i = j then 1 else 0 := by
  split_ifs with h h'
  · exact unitriangularEntryEquiv_symm_apply_upper _ h
  · subst h'
    exact (borelMatrixUpperUnipotent X).property.2 i
  · exact (borelMatrixUpperUnipotent X).property.1 (lt_of_le_of_ne (not_lt.mp h) (Ne.symm h'))

end Entries

variable {F : Type u} [Field F] [NumberField F] {m : ℕ}

local notation "RP" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "CP" => {v : InfinitePlace F // InfinitePlace.IsComplex v}

/-- The positions of `permutationInversions (m + 1) w⁻¹` are the inversion roots of `w`. -/
def inversionEquiv (w : Equiv.Perm (Fin (m + 1))) :
    InversionRoot w ≃ ↥(permutationInversions (m + 1) w⁻¹) :=
  Equiv.subtypeEquivRight fun ij => by simp [IsInversionRoot, permutationInversions]

/-- The upper unitriangular adelic matrix `n(Y)` with the entries `Y` at the positions
`permutationInversions (m + 1) w⁻¹`. -/
def inversionUnipotentElement (w : Equiv.Perm (Fin (m + 1)))
    (Y : ↥(permutationInversions (m + 1) w⁻¹) → Adeles F) : AdelicGL F (m + 1) :=
  (borelMatrixUpperUnipotent (weylInversionMatrix w Y)).val

/-- The adelic matrix `P_w⁻¹ n(Y)`. -/
def inversionElement (w : Equiv.Perm (Fin (m + 1)))
    (Y : ↥(permutationInversions (m + 1) w⁻¹) → Adeles F) : AdelicGL F (m + 1) :=
  (permutation (m + 1) (Adeles F) w)⁻¹ * inversionUnipotentElement w Y

section Components

variable {R : Type*} [Field R] [TopologicalSpace R] [IsTopologicalRing R]

theorem map_inversionUnipotentElement (φ : Adeles F →+* R) (w : Equiv.Perm (Fin (m + 1)))
    (Y : ↥(permutationInversions (m + 1) w⁻¹) → Adeles F) :
    Matrix.GeneralLinearGroup.map φ (inversionUnipotentElement w Y) =
      ((inversionCoordinates w).symm fun k => φ (Y (inversionEquiv w k))).val := by
  apply Units.ext
  ext i j
  change φ ((inversionUnipotentElement w Y).val i j) = _
  rw [inversionUnipotentElement, borelMatrixUpperUnipotent_entry, inversionCoordinates_symm_entry]
  by_cases h : IsInversionRoot w (i, j)
  · have hm : (i, j) ∈ permutationInversions (m + 1) w⁻¹ := (inversionEquiv w ⟨(i, j), h⟩).2
    simp only [h, h.1, ↓reduceDIte, ↓reduceIte, weylInversionMatrix, Matrix.of_apply, hm]
    rfl
  · have hm : (i, j) ∉ permutationInversions (m + 1) w⁻¹ := fun hm =>
      h ((inversionEquiv w).symm ⟨(i, j), hm⟩).2
    simp only [h, ↓reduceDIte, weylInversionMatrix, Matrix.of_apply, hm]
    split_ifs <;> simp_all

theorem map_inversionElement (φ : Adeles F →+* R) (w : Equiv.Perm (Fin (m + 1)))
    (Y : ↥(permutationInversions (m + 1) w⁻¹) → Adeles F) :
    Matrix.GeneralLinearGroup.map φ (inversionElement w Y) =
      (permutation (m + 1) R w)⁻¹ *
        ((inversionCoordinates w).symm fun k => φ (Y (inversionEquiv w k))).val := by
  rw [inversionElement, map_mul, map_inv, Langlands.Automorphic.map_permutation, map_inversionUnipotentElement]

theorem realPart_eq_map (v : RP) (g : AdelicGL F (m + 1)) :
    realPart v g = Matrix.GeneralLinearGroup.map ((realPlaceHom v).comp (RingHom.fst _ _)) g := by
  apply Units.ext
  ext i j
  rw [realComponent_apply]
  rfl

theorem complexPart_eq_map (w : CP) (g : AdelicGL F (m + 1)) :
    complexPart w g =
      Matrix.GeneralLinearGroup.map ((complexPlaceHom w).comp (RingHom.fst _ _)) g := by
  apply Units.ext
  ext i j
  rw [complexComponent_apply]
  rfl

theorem realPart_inversionElement (v : RP) (w : Equiv.Perm (Fin (m + 1)))
    (Y : ↥(permutationInversions (m + 1) w⁻¹) → Adeles F) :
    realPart v (inversionElement w Y) = (permutation (m + 1) ℝ w)⁻¹ *
      ((inversionCoordinates w).symm fun k => realCoordinates v Y (inversionEquiv w k)).val := by
  rw [realPart_eq_map, map_inversionElement]
  rfl

theorem complexPart_inversionElement (v : CP) (w : Equiv.Perm (Fin (m + 1)))
    (Y : ↥(permutationInversions (m + 1) w⁻¹) → Adeles F) :
    complexPart v (inversionElement w Y) = (permutation (m + 1) ℂ w)⁻¹ *
      ((inversionCoordinates w).symm fun k => complexCoordinates v Y (inversionEquiv w k)).val := by
  rw [complexPart_eq_map, map_inversionElement]
  rfl

theorem finiteComponent_inversionElement (v : FinitePlace F) (w : Equiv.Perm (Fin (m + 1)))
    (Y : ↥(permutationInversions (m + 1) w⁻¹) → Adeles F) :
    finiteComponent v (inversionElement w Y) = (permutation (m + 1) (FiniteCompletion F v) w)⁻¹ *
      ((inversionCoordinates w).symm fun k => AdelicCoordinateExhaustion.component v Y (inversionEquiv w k)).val :=
  map_inversionElement (finiteProjection F v) w Y

end Components

/-! ### Integrality outside `S` -/

section Integrality

theorem permutation_mem_integralGL (v : FinitePlace F) (w : Equiv.Perm (Fin (m + 1))) :
    permutation (m + 1) (FiniteCompletion F v) w ∈ integralGL v m := by
  have h01 : ∀ σ : Equiv.Perm (Fin (m + 1)), ∀ i j,
      (permutation (m + 1) (FiniteCompletion F v) σ) i j ∈
        v.adicCompletionIntegers F := by
    intro σ i j
    rw [permutation_entry]
    split_ifs
    · exact (v.adicCompletionIntegers F).one_mem
    · exact (v.adicCompletionIntegers F).zero_mem
  refine (mem_integralGL_iff v).mpr ⟨h01 w, ?_⟩
  rw [← map_inv]
  exact h01 w⁻¹

theorem mem_integralGL_of_mem_upperUnipotent (v : FinitePlace F)
    {u : GeneralLinear (m + 1) (FiniteCompletion F v)} (hu : u ∈ Langlands.GeneralLinear.upperUnipotent (m + 1) (FiniteCompletion F v))
    (h : ∀ i j, u i j ∈ v.adicCompletionIntegers F) : u ∈ integralGL v m := by
  refine (mem_integralGL_iff v).mpr ⟨h, fun i j => ?_⟩
  have hdet : (u : Matrix (Fin (m + 1)) (Fin (m + 1)) (FiniteCompletion F v)).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hu.1]
    exact Finset.prod_eq_one fun i _ => hu.2 i
  rw [Matrix.coe_units_inv]
  exact inv_mem_of_forall_mem (v.adicCompletionIntegers F).toSubring h
    (by rw [hdet, inv_one]; exact (v.adicCompletionIntegers F).one_mem) i j

theorem isIntegralOutside_inversionElement {S : Finset (FinitePlace F)}
    {w : Equiv.Perm (Fin (m + 1))} {Y : ↥(permutationInversions (m + 1) w⁻¹) → Adeles F}
    (hY : Y ∈ AdelicCoordinateExhaustion.integralOutside _ S) : IsIntegralOutside S (inversionElement w Y) := by
  intro v hv
  rw [finiteComponent_inversionElement]
  refine (integralGL v m).mul_mem ((integralGL v m).inv_mem (permutation_mem_integralGL v w)) ?_
  refine mem_integralGL_of_mem_upperUnipotent v
    (inversionUnipotent_le_upperUnipotent w (Subtype.property _)) fun i j => ?_
  rw [inversionCoordinates_symm_entry]
  split_ifs
  · exact hY v hv _
  · exact (v.adicCompletionIntegers F).one_mem
  · exact (v.adicCompletionIntegers F).zero_mem

end Integrality

/-! ### Convergence -/

section Convergence

local instance completionMeasurableSpace (v : FinitePlace F) :
    MeasurableSpace (FiniteCompletion F v) := borel _

local instance completionBorelSpace (v : FinitePlace F) :
    BorelSpace (FiniteCompletion F v) := ⟨rfl⟩

local instance completionLocallyCompact (v : FinitePlace F) :
    LocallyCompactSpace (FiniteCompletion F v) :=
  (isCompact_adicCompletionIntegers F v).locallyCompactSpace_of_mem_nhds_of_addGroup
    ((Valued.isOpen_valuationSubring _).mem_nhds (v.adicCompletionIntegers F).zero_mem)

local instance completionSecondCountable (v : FinitePlace F) :
    SecondCountableTopology (FiniteCompletion F v) :=
  finiteCompletion_secondCountableTopology F v

local instance adelesMeasurableSpace : MeasurableSpace (Adeles F) := borel _

local instance adelesBorelSpace : BorelSpace (Adeles F) := ⟨rfl⟩

open scoped Classical in
/-- **Adelic Gindikin–Karpelevich convergence.** If `s_i − s_j > j − i` whenever `i < j` and
`w j < w i`, the Iwasawa weight `Y ↦ iwasawaWeight F (m + 1) s (P_w⁻¹ n(Y))` is integrable, for the
product of copies of an additive Haar measure `μ` on `𝔸_F`, on the coordinates `Y` that are
integral at every finite place outside `S`. -/
theorem integrableOn_iwasawaWeight (μ : Measure (Adeles F)) [μ.IsAddHaarMeasure]
    (S : Finset (FinitePlace F)) {s : Fin (m + 1) → ℝ} {w : Equiv.Perm (Fin (m + 1))}
    (hs : ∀ i j : Fin (m + 1), i < j → w j < w i → ((j : ℕ) : ℝ) - (i : ℕ) < s i - s j) :
    IntegrableOn (fun Y : ↥(permutationInversions (m + 1) w⁻¹) → Adeles F =>
        iwasawaWeight F (m + 1) s (inversionElement w Y))
      (AdelicCoordinateExhaustion.integralOutside _ S) (Measure.pi fun _ => μ) := by
  set e := inversionEquiv (m := m) w
  set hR : RP → (↥(permutationInversions (m + 1) w⁻¹) → ℝ) → ℂ := fun _ x =>
    ((sphericalWeight s ((permutation (m + 1) ℝ w)⁻¹ *
      ((inversionCoordinates w).symm fun k => x (e k)).val) : ℝ) : ℂ) with hR_def
  set hC : CP → (↥(permutationInversions (m + 1) w⁻¹) → ℂ) → ℂ := fun _ x =>
    ((sphericalWeight (fun i => 2 * s i) ((permutation (m + 1) ℂ w)⁻¹ *
      ((inversionCoordinates w).symm fun k => x (e k)).val) : ℝ) : ℂ) with hC_def
  set hS : ∀ v : S, (↥(permutationInversions (m + 1) w⁻¹) → FiniteCompletion F v.1) → ℂ :=
    fun v x => ((finiteWeight v.1 s ((permutation (m + 1) (FiniteCompletion F v.1) w)⁻¹ *
      ((inversionCoordinates w).symm fun k => x (e k)).val) : ℝ) : ℂ) with hS_def
  have hint := integrableOn_prod_local (fun _ : RP => (volume : Measure ℝ))
    (fun _ : CP => (volume : Measure ℂ)) (fun v : S => Measure.addHaar) μ hR hC hS
    (fun _ => integrable_comp_reindex volume e (integrable_sphericalWeight volume
      (rootCondition_real hs)))
    (fun _ => integrable_comp_reindex volume e (integrable_sphericalWeight volume
      (rootCondition_complex hs)))
    (fun v => integrable_comp_reindex Measure.addHaar e
      (integrable_finiteWeight v.1 Measure.addHaar hs))
  have hcpx : IntegrableOn (fun Y : ↥(permutationInversions (m + 1) w⁻¹) → Adeles F =>
      ((iwasawaWeight F (m + 1) s (inversionElement w Y) : ℝ) : ℂ))
      (AdelicCoordinateExhaustion.integralOutside _ S) (Measure.pi fun _ => μ) := by
    refine hint.congr_fun (fun Y hY => ?_) (AdelicCoordinateExhaustion.measurableSet_integralOutside _)
    rw [iwasawaWeight_eq_prod S s (isIntegralOutside_inversionElement hY)]
    push_cast
    simp only [hR_def, hC_def, hS_def, realPart_inversionElement, complexPart_inversionElement,
      finiteComponent_inversionElement]
    rfl
  simpa using hcpx.re

end Convergence

end Langlands.Global.AdelicGindikinKarpelevich
