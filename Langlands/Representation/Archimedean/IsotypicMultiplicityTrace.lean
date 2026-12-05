import Langlands.Representation.Archimedean.IsotypicMultiplicitySpace
import Langlands.Analysis.HilbertSumTraceProof
import Langlands.Analysis.OperatorTraceIsometry
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Traces on the multiplicity space of a matrix type

Let `π` be a representation of a group `G` on a complex Hilbert space `E`, unitary on a subgroup
`K`, and `τ` a unitary irreducible matrix representation of `K` of dimension `d ≠ 0`. Write
`P = multiplicitySpace π K τ` and `E_τ = isotypicSubspace π K d τ`.

* `coordinateMap π K τ i : P →L[ℂ] E` is `x ↦ √d · x_i`. By the orthogonality of the coordinates
  (`natCast_mul_inner_apply`) these maps are isometries with mutually orthogonal ranges
  (`inner_coordinateMap`), contained in `E_τ` (`coordinateMap_mem_isotypicSubspace`), whose
  closed sum contains `E_τ` (`isotypicSubspace_le`).
* `inducedOperator Y hY : P →L[ℂ] P` is the operator `(x_i) ↦ (Y x_i)` induced by an operator `Y`
  of `E` commuting with `π(K)`.
* `trace_comp_starProjection` (**main theorem**): if `Y ∘ pr_{E_τ}` is trace class, then the
  induced operator is trace class and `tr(Y ∘ pr_{E_τ}) = d · tr(Y_P)`.
* `exists_integral_trace_multiplicityAction`: if `Y v = ∫ f(a) π(j a) v dν(a)` with integrable
  integrands, for a group `A` mapped to `G` by `j` with `j(A)` commuting with `K`, then `Y`
  commutes with `π(K)` (`integral_commute`), the induced operator is
  `x ↦ ∫ f(a) · a x dν(a)` for the action `multiplicityAction` of `A` on `P`
  (`inducedOperator_eq_integral`), and so this operator is trace class with
  `d · tr = tr(Y ∘ pr_{E_τ})` whenever `Y ∘ pr_{E_τ}` is trace class.

For a compact subgroup `K`, the Library's `compactAverage_isotypicWeight` identifies, under its
continuity hypotheses, `pr_{E_τ}` with the average of `d · conj(tr τ(k)) π(k)` over the Haar
probability measure of `K`; with that identification the trace of `Y` composed
with this average is `d` times the trace of the integrated action of `A` on the multiplicity
space. See `IsotypicMultiplicityTrace.md`.
-/

noncomputable section

open scoped InnerProductSpace Matrix
open MeasureTheory Langlands.Analysis.OperatorIdeals

set_option autoImplicit false

namespace Langlands.Archimedean

variable {G : Type*} [Group G] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] (π : G →* (E →L[ℂ] E)) (K : Subgroup G) {d : ℕ}
  (τ : K →* Matrix (Fin d) (Fin d) ℂ)

/-! ## The coordinate isometries -/

/-- The map `x ↦ √d · x_i` from the multiplicity space to `E`. -/
def coordinateMap (i : Fin d) : multiplicitySpace π K τ →L[ℂ] E :=
  ((Real.sqrt d : ℝ) : ℂ) •
    (PiLp.proj 2 (fun _ : Fin d => E) i).comp (multiplicitySpace π K τ).subtypeL

omit [CompleteSpace E] in
theorem coordinateMap_apply (i : Fin d) (x : multiplicitySpace π K τ) :
    coordinateMap π K τ i x = ((Real.sqrt d : ℝ) : ℂ) • (x : PiLp 2 (fun _ : Fin d => E)) i :=
  rfl

/-- The range of `coordinateMap π K τ i`. -/
def coordinateRange (i : Fin d) : Submodule ℂ E :=
  LinearMap.range (coordinateMap π K τ i : multiplicitySpace π K τ →ₗ[ℂ] E)

variable {π K τ}

section Unitary

variable (hu : ∀ (k : K) (v w : E), ⟪π k v, π k w⟫_ℂ = ⟪v, w⟫_ℂ)
  (hτu : ∀ k, τ k ∈ Matrix.unitaryGroup (Fin d) ℂ)
  (hτi : ∀ W : Submodule ℂ (Fin d → ℂ), (∀ k, ∀ v ∈ W, τ k *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)

include hu hτu hτi

omit [CompleteSpace E] in
/-- The coordinate maps are isometries with mutually orthogonal ranges. -/
theorem inner_coordinateMap (x y : multiplicitySpace π K τ) (i l : Fin d) :
    ⟪coordinateMap π K τ i x, coordinateMap π K τ l y⟫_ℂ = if i = l then ⟪x, y⟫_ℂ else 0 := by
  rw [coordinateMap_apply, coordinateMap_apply, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg d), Complex.ofReal_natCast,
    natCast_mul_inner_apply hu hτu hτi x.2 y.2 i l, Submodule.coe_inner]

/-- `coordinateMap π K τ i` as a linear isometry. -/
def coordinateIsometry (i : Fin d) : multiplicitySpace π K τ →ₗᵢ[ℂ] E :=
  (coordinateMap π K τ i : multiplicitySpace π K τ →ₗ[ℂ] E).isometryOfInner fun x y => by
    simpa using inner_coordinateMap hu hτu hτi x y i i

/-- The multiplicity space is isometric to the range of each coordinate map. -/
def coordinateEquiv (i : Fin d) : multiplicitySpace π K τ ≃ₗᵢ[ℂ] coordinateRange π K τ i :=
  (coordinateIsometry hu hτu hτi i).equivRange

omit [CompleteSpace E] in
@[simp]
theorem coordinateEquiv_apply (i : Fin d) (x : multiplicitySpace π K τ) :
    (coordinateEquiv hu hτu hτi i x : E) = coordinateMap π K τ i x :=
  rfl

theorem completeSpace_coordinateRange (i : Fin d) : CompleteSpace (coordinateRange π K τ i) := by
  have h : IsComplete (coordinateRange π K τ i : Set E) := by
    rw [coordinateRange, LinearMap.coe_range]
    exact (coordinateIsometry hu hτu hτi i).isometry.isUniformInducing.isComplete_range
  exact h.completeSpace_coe

end Unitary

/-! ## The coordinates and the isotypic subspace -/

omit [CompleteSpace E] in
theorem coordinateMap_mem_isotypicSubspace (i : Fin d) (x : multiplicitySpace π K τ) :
    coordinateMap π K τ i x ∈ Langlands.Analysis.isotypicSubspace π K d τ := by
  rw [coordinateMap_apply]
  refine Submodule.smul_mem _ _ (Submodule.le_topologicalClosure _ ?_)
  let T := multiplicitySpaceEquiv π K τ x
  have hT : (T : (Fin d → ℂ) →ₗ[ℂ] E) (Pi.single i 1) = (x : PiLp 2 (fun _ : Fin d => E)) i := by
    rw [multiplicitySpaceEquiv_apply]
    simp [Pi.single_apply]
  rw [← hT]
  exact Submodule.mem_iSup_of_mem (T : (Fin d → ℂ) →ₗ[ℂ] E)
    (Submodule.mem_iSup_of_mem T.2 (LinearMap.mem_range_self _ _))

omit [CompleteSpace E] in
theorem coordinateRange_le_isotypicSubspace (i : Fin d) :
    coordinateRange π K τ i ≤ Langlands.Analysis.isotypicSubspace π K d τ := by
  intro y hy
  obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
  exact coordinateMap_mem_isotypicSubspace i x

omit [CompleteSpace E] in
/-- The isotypic subspace lies in the closed sum of the ranges of the coordinate maps. -/
theorem isotypicSubspace_le :
    Langlands.Analysis.isotypicSubspace π K d τ ≤
      (⨆ i, coordinateRange π K τ i).topologicalClosure := by
  refine Submodule.topologicalClosure_mono (iSup₂_le fun T hT => ?_)
  intro y hy
  obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hy
  let x := (multiplicitySpaceEquiv π K τ).symm ⟨T, hT⟩
  have hx : T v = ∑ i, v i • (x : PiLp 2 (fun _ : Fin d => E)) i := by
    rw [← multiplicitySpaceEquiv_apply, LinearEquiv.apply_symm_apply]
  rw [hx]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  have hd : (Real.sqrt d : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Fin.pos i))
  have : (x : PiLp 2 (fun _ : Fin d => E)) i =
      coordinateMap π K τ i (((Real.sqrt d : ℝ) : ℂ)⁻¹ • x) := by
    rw [map_smul, coordinateMap_apply, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hd),
      one_smul]
  rw [this]
  exact Submodule.mem_iSup_of_mem i (LinearMap.mem_range_self _ _)

/-! ## The induced operator -/

/-- The operator `(x_i) ↦ (Y x_i)` of the multiplicity space induced by an operator `Y` of `E`
commuting with `π(K)`. -/
def inducedOperator (Y : E →L[ℂ] E) (hY : ∀ (k : K) (v : E), π k (Y v) = Y (π k v)) :
    multiplicitySpace π K τ →L[ℂ] multiplicitySpace π K τ :=
  ((diagonalOperator Y).comp (multiplicitySpace π K τ).subtypeL).codRestrict _
    fun x => diagonalOperator_mem hY x.2

omit [CompleteSpace E] in
@[simp]
theorem inducedOperator_apply (Y : E →L[ℂ] E) (hY : ∀ (k : K) (v : E), π k (Y v) = Y (π k v))
    (x : multiplicitySpace π K τ) (i : Fin d) :
    (inducedOperator Y hY x : PiLp 2 (fun _ : Fin d => E)) i =
      Y ((x : PiLp 2 (fun _ : Fin d => E)) i) :=
  rfl

omit [CompleteSpace E] in
theorem coordinateMap_inducedOperator (Y : E →L[ℂ] E)
    (hY : ∀ (k : K) (v : E), π k (Y v) = Y (π k v)) (i : Fin d) (x : multiplicitySpace π K τ) :
    coordinateMap π K τ i (inducedOperator Y hY x) = Y (coordinateMap π K τ i x) := by
  rw [coordinateMap_apply, coordinateMap_apply, inducedOperator_apply, map_smul]

/-! ## The trace -/

/-- The summands of the Hilbert sum decomposition `E = (⊕_i range V_i) ⊕ E_τᗮ`. -/
def coordinateSummand (o : Option (Fin d)) : Submodule ℂ E :=
  o.elim (Langlands.Analysis.isotypicSubspace π K d τ)ᗮ (coordinateRange π K τ)

/-- **The trace on the multiplicity space.** Let `π` be unitary on `K`, `τ` unitary and
irreducible of dimension `d ≠ 0`, and `Y` an operator commuting with `π(K)`. If
`Y ∘ pr_{E_τ}` is trace class, where `pr_{E_τ}` is the orthogonal projection onto the
isotypic subspace, then the induced operator on the multiplicity space is trace class and
`tr(Y ∘ pr_{E_τ}) = d · tr(Y_P)`. -/
theorem trace_comp_starProjection
    (hu : ∀ (k : K) (v w : E), ⟪π k v, π k w⟫_ℂ = ⟪v, w⟫_ℂ)
    (hτu : ∀ k, τ k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hτi : ∀ W : Submodule ℂ (Fin d → ℂ), (∀ k, ∀ v ∈ W, τ k *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hd : d ≠ 0) (Y : E →L[ℂ] E) (hY : ∀ (k : K) (v : E), π k (Y v) = Y (π k v))
    (htc : IsTraceClass (Y ∘L (Langlands.Analysis.isotypicSubspace π K d τ).starProjection)) :
    IsTraceClass (inducedOperator (τ := τ) Y hY) ∧
      operatorTrace (Y ∘L (Langlands.Analysis.isotypicSubspace π K d τ).starProjection) =
        d * operatorTrace (inducedOperator (τ := τ) Y hY) := by
  set Eτ := Langlands.Analysis.isotypicSubspace π K d τ
  set B := Y ∘L Eτ.starProjection
  let W : Option (Fin d) → Submodule ℂ E := coordinateSummand (π := π) (K := K) (τ := τ)
  have hWc : ∀ o, CompleteSpace (W o) := by
    rintro (_ | i)
    · change CompleteSpace (Eτᗮ : Submodule ℂ E)
      infer_instance
    · exact completeSpace_coordinateRange hu hτu hτi i
  -- the Hilbert sum
  have hortho : OrthogonalFamily ℂ (fun o => W o) fun o => (W o).subtypeₗᵢ := by
    rw [orthogonalFamily_iff_pairwise]
    rintro (_ | i) (_ | l) hil
    · exact absurd rfl hil
    · exact (Submodule.isOrtho_orthogonal_left Eτ).mono_right
        (coordinateRange_le_isotypicSubspace l)
    · exact ((Submodule.isOrtho_orthogonal_left Eτ).mono_right
        (coordinateRange_le_isotypicSubspace i)).symm
    · have hil' : i ≠ l := fun h => hil (congrArg some h)
      rw [Function.onFun, Submodule.isOrtho_iff_inner_eq]
      intro u hu' v hv'
      obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hu'
      obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hv'
      change ⟪coordinateMap π K τ i x, coordinateMap π K τ l y⟫_ℂ = 0
      rw [inner_coordinateMap hu hτu hτi]
      exact ite_eq_right_iff.mpr fun h => absurd h hil'
  have htotal : ⊤ ≤ (⨆ o, W o).topologicalClosure := by
    rw [← Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := Eτ)]
    refine sup_le ?_ ?_
    · refine (isotypicSubspace_le (π := π)).trans (Submodule.topologicalClosure_mono ?_)
      exact iSup_le fun i => le_iSup (f := W) (some i)
    · exact (le_iSup (f := W) none).trans (Submodule.le_topologicalClosure _)
  have hW : IsHilbertSum ℂ (fun o => W o) fun o => (W o).subtypeₗᵢ :=
    IsHilbertSum.mkInternal _ hortho htotal
  obtain ⟨htcW, -, hsum, -⟩ := hilbertSumTrace.2 E (Option (Fin d)) W hW B htc
  -- the compression to `E_τᗮ` vanishes
  have hnone : (W none).orthogonalProjectionOnto ∘L B ∘L (W none).subtypeL = 0 := by
    refine ContinuousLinearMap.ext fun x => ?_
    have hx : Eτ.starProjection (x : E) = 0 := by
      rw [Submodule.starProjection_apply,
        Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (show (x : E) ∈ Eτᗮ from x.2),
        Submodule.coe_zero]
    simp [B, hx]
  -- the compression to the range of a coordinate map is the conjugate of the induced operator
  have hsome (i : Fin d) :
      (W (some i)).orthogonalProjectionOnto ∘L B ∘L (W (some i)).subtypeL =
        isometryConj (coordinateEquiv hu hτu hτi i) (inducedOperator (τ := τ) Y hY) := by
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨x, rfl⟩ := (coordinateEquiv hu hτu hτi i).surjective w
    refine Eq.trans ?_
      (isometryConj_apply (coordinateEquiv hu hτu hτi i) (inducedOperator (τ := τ) Y hY) x).symm
    have h1 : Eτ.starProjection (coordinateMap π K τ i x) = coordinateMap π K τ i x :=
      Submodule.starProjection_eq_self_iff.mpr (coordinateMap_mem_isotypicSubspace i x)
    have h2 : B (coordinateEquiv hu hτu hτi i x : E) =
        (coordinateEquiv hu hτu hτi i (inducedOperator (τ := τ) Y hY x) : E) := by
      change Y (Eτ.starProjection (coordinateMap π K τ i x)) =
        coordinateMap π K τ i (inducedOperator (τ := τ) Y hY x)
      rw [h1, coordinateMap_inducedOperator]
    change (W (some i)).orthogonalProjectionOnto (B (coordinateEquiv hu hτu hτi i x : E)) = _
    rw [h2]
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (K := W (some i)) (coordinateEquiv hu hτu hτi i (inducedOperator (τ := τ) Y hY x))
  have i0 : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
  have htcP : IsTraceClass (inducedOperator (τ := τ) Y hY) := by
    have := completeSpace_coordinateRange hu hτu hτi i0
    have h := isTraceClass_isometryConj (coordinateEquiv hu hτu hτi i0).symm _
      ((hsome i0) ▸ htcW (some i0))
    rwa [isometryConj_symm] at h
  refine ⟨htcP, ?_⟩
  have htr (i : Fin d) :
      operatorTrace ((W (some i)).orthogonalProjectionOnto ∘L B ∘L (W (some i)).subtypeL) =
        operatorTrace (inducedOperator (τ := τ) Y hY) := by
    have := completeSpace_coordinateRange hu hτu hτi i
    rw [hsome i]
    exact operatorTrace_isometryConj _ _ htcP
  rw [hsum.unique (hasSum_fintype _), Fintype.sum_option, hnone, operatorTrace_zero, zero_add]
  simp only [htr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ## Integrated operators -/

section Integrated

variable {A : Type*} [Group A] [MeasurableSpace A] (ν : Measure A) (j : A →* G)
  (hcomm : ∀ (a : A) (k : K), j a * k = k * j a) (f : A → ℂ)

include hcomm in
/-- An operator `Y v = ∫ f(a) π(j a) v dν(a)`, with integrable integrands, commutes with `π(K)`
when `j(A)` commutes with `K`. -/
theorem integral_commute {Y : E →L[ℂ] E}
    (hYf : ∀ v : E, Integrable (fun a => f a • π (j a) v) ν ∧ Y v = ∫ a, f a • π (j a) v ∂ν)
    (k : K) (v : E) : π k (Y v) = Y (π k v) := by
  rw [(hYf v).2, (hYf (π k v)).2, ← ContinuousLinearMap.integral_comp_comm _ (hYf v).1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  change π k (f a • π (j a) v) = f a • π (j a) (π k v)
  rw [map_smul, multiplicityAction_commute π K j hcomm a k v]

/-- **The induced operator of an integrated operator.** If `Y v = ∫ f(a) π(j a) v dν(a)` with
integrable integrands, then the induced operator on the multiplicity space is
`x ↦ ∫ f(a) · a x dν(a)` for the action `multiplicityAction` of `A`, again with integrable
integrands. -/
theorem inducedOperator_eq_integral {Y : E →L[ℂ] E}
    (hYf : ∀ v : E, Integrable (fun a => f a • π (j a) v) ν ∧ Y v = ∫ a, f a • π (j a) v ∂ν)
    (x : multiplicitySpace π K τ) :
    Integrable (fun a => f a • multiplicityAction π K τ j hcomm a x) ν ∧
      inducedOperator (τ := τ) Y (integral_commute ν j hcomm f hYf) x =
        ∫ a, f a • multiplicityAction π K τ j hcomm a x ∂ν := by
  let P := multiplicitySpace π K τ
  have hcoord (i : Fin d) : Integrable (fun a =>
      ((f a • multiplicityAction π K τ j hcomm a x : P) : PiLp 2 (fun _ : Fin d => E)) i) ν :=
    (hYf ((x : PiLp 2 (fun _ : Fin d => E)) i)).1
  have hint : Integrable (fun a => f a • multiplicityAction π K τ j hcomm a x) ν := by
    rw [← LipschitzWith.integrable_comp_iff_of_antilipschitz P.subtypeₗᵢ.lipschitzWith
      P.subtypeₗᵢ.antilipschitzWith (map_zero _)]
    exact Integrable.of_eval_piLp hcoord
  refine ⟨hint, Subtype.ext (PiLp.ext fun i => ?_)⟩
  have h1 : ((∫ a, f a • multiplicityAction π K τ j hcomm a x ∂ν : P) :
      PiLp 2 (fun _ : Fin d => E)) =
        ∫ a, ((f a • multiplicityAction π K τ j hcomm a x : P) : PiLp 2 (fun _ : Fin d => E)) ∂ν :=
    (P.subtypeₗᵢ.integral_comp_comm _).symm
  rw [h1, eval_integral_piLp hcoord, inducedOperator_apply, (hYf _).2]
  rfl

/-- **The trace of an integrated operator on the multiplicity space.** Let `π` be unitary on
`K`, `τ` unitary and irreducible of dimension `d ≠ 0`, and `Y v = ∫ f(a) π(j a) v dν(a)` with
integrable integrands, `j(A)` commuting with `K`. If `Y ∘ pr_{E_τ}` is trace class, then the
operator `x ↦ ∫ f(a) · a x dν(a)` of the multiplicity space is trace class, with
`d · tr = tr(Y ∘ pr_{E_τ})`. -/
theorem exists_integral_trace_multiplicityAction
    (hu : ∀ (k : K) (v w : E), ⟪π k v, π k w⟫_ℂ = ⟪v, w⟫_ℂ)
    (hτu : ∀ k, τ k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hτi : ∀ W : Submodule ℂ (Fin d → ℂ), (∀ k, ∀ v ∈ W, τ k *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hd : d ≠ 0) {Y : E →L[ℂ] E}
    (hYf : ∀ v : E, Integrable (fun a => f a • π (j a) v) ν ∧ Y v = ∫ a, f a • π (j a) v ∂ν)
    (htc : IsTraceClass (Y ∘L (Langlands.Analysis.isotypicSubspace π K d τ).starProjection)) :
    ∃ T : multiplicitySpace π K τ →L[ℂ] multiplicitySpace π K τ, IsTraceClass T ∧
      (d : ℂ) * operatorTrace T =
        operatorTrace (Y ∘L (Langlands.Analysis.isotypicSubspace π K d τ).starProjection) ∧
      ∀ x, Integrable (fun a => f a • multiplicityAction π K τ j hcomm a x) ν ∧
        T x = ∫ a, f a • multiplicityAction π K τ j hcomm a x ∂ν := by
  obtain ⟨htcP, htr⟩ := trace_comp_starProjection hu hτu hτi hd Y
    (integral_commute ν j hcomm f hYf) htc
  exact ⟨_, htcP, htr.symm, inducedOperator_eq_integral ν j hcomm f hYf⟩

end Integrated

end Langlands.Archimedean
