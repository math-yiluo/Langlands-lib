import Langlands.Stabilization.Geometric.AdelicCentralFinitenessProof
import Langlands.Stabilization.Geometric.LocalProduct
import Langlands.Global.FiniteCompletionLocalField
import Langlands.LinearAlgebra.BoundedMatrixPowers
import Langlands.AlgebraicGeometry.PointTopology.AffineBoundedCompactness
import Langlands.GroupScheme.Lie.SemisimpleNilpotentMatrix
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! # Arithmetic finiteness inputs for central translates -/

noncomputable section

open Polynomial Filter Topology
open scoped Matrix

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric.TranslateFiniteness

open Langlands.Global

section Archimedean

variable {n : Type} [Fintype n] [DecidableEq n]

/-- A root of the characteristic polynomial of a complex matrix with bounded powers has
absolute value at most one. -/
theorem norm_le_one_of_mem_roots {A : Matrix n n ℂ} {B : ℝ}
    (hB : ∀ k : ℕ, ∀ i j, ‖(A ^ k) i j‖ ≤ B) {μ : ℂ} (hμ : μ ∈ A.charpoly.roots) :
    ‖μ‖ ≤ 1 := by
  classical
  have hroot : A.charpoly.IsRoot μ := (Polynomial.mem_roots'.mp hμ).2
  have hspec := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hroot
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hspec
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hspec
  have hAv : A *ᵥ v = μ • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
      Matrix.one_mulVec] at hv
    exact hv.symm
  have hpow : ∀ k : ℕ, (A ^ k) *ᵥ v = μ ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hAv, smul_smul, pow_succ]
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 (funext h)
  set S : ℝ := ∑ j, ‖v j‖
  have hbound : ∀ k : ℕ, ‖μ‖ ^ k * ‖v i‖ ≤ B * S := by
    intro k
    have h1 : ‖μ‖ ^ k * ‖v i‖ = ‖((A ^ k) *ᵥ v) i‖ := by
      rw [hpow k, Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow]
    rw [h1, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB k i j) (norm_nonneg _)
  by_contra hlt
  push Not at hlt
  have hvi : 0 < ‖v i‖ := norm_pos_iff.mpr hi
  obtain ⟨k, hk⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt hlt).eventually_gt_atTop (B * S / ‖v i‖)).exists
  have := hbound k
  rw [div_lt_iff₀ hvi] at hk
  linarith

/-- A complex matrix whose powers have uniformly bounded entries has trace of absolute
value at most the size of the matrix. -/
theorem norm_trace_le_card {A : Matrix n n ℂ} {B : ℝ}
    (hB : ∀ k : ℕ, ∀ i j, ‖(A ^ k) i j‖ ≤ B) :
    ‖A.trace‖ ≤ Fintype.card n := by
  rw [Matrix.trace_eq_sum_roots_charpoly]
  calc ‖A.charpoly.roots.sum‖ ≤ (A.charpoly.roots.map (fun x => ‖x‖)).sum :=
        norm_multiset_sum_le _
    _ ≤ (A.charpoly.roots.map (fun x => ‖x‖)).card • (1 : ℝ) := by
        apply Multiset.sum_le_card_nsmul
        intro x hx
        obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hx
        exact norm_le_one_of_mem_roots hB hμ
    _ ≤ Fintype.card n := by
        rw [Multiset.card_map, nsmul_eq_mul, mul_one]
        exact_mod_cast (Polynomial.card_roots' _).trans (Matrix.charpoly_natDegree_eq_dim A).le

end Archimedean

section Places

variable {F : Type u} [Field F] [NumberField F] {n : Type} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The entries of the members of a compact set of matrices form a compact set. -/
theorem isCompact_entries {K : Type u} [TopologicalSpace K] {S : Set (Matrix n n K)}
    (hS : IsCompact S) : IsCompact (⋃ i, ⋃ j, (fun M : Matrix n n K => M i j) '' S) :=
  isCompact_iUnion fun i => isCompact_iUnion fun j =>
    hS.image (continuous_id.matrix_elem i j)

/-- At a finite place, a matrix whose powers lie in a compact set has integral trace. -/
theorem valued_trace_le_one (v : FinitePlace F) {A : Matrix n n (FiniteCompletion F v)}
    {S : Set (Matrix n n (FiniteCompletion F v))} (hS : IsCompact S) (hA : ∀ k : ℕ, A ^ k ∈ S) :
    Valued.v A.trace ≤ 1 := by
  let := FiniteCompletion.valuativeRel v
  have := FiniteCompletion.isNonarchimedeanLocalField v
  obtain ⟨b, hb, hbd⟩ :=
    Langlands.AlgebraicGeometry.PointTopology.IsCompact.exists_valuative_bound
      (isCompact_entries hS)
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [Matrix.trace]
  · have h := Langlands.LinearAlgebra.charpoly_coeff_vle_one_of_bounded_powers A
      ⟨b, hb, fun k i j => hbd _ (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr
        ⟨j, ⟨A ^ k, hA k, rfl⟩⟩⟩)⟩ (Fintype.card n - 1)
    rw [Matrix.trace_eq_neg_charpoly_coeff, Valuation.map_neg]
    exact ((FiniteCompletion.valuativeRel_vle v _ _).mp h).trans_eq (map_one _)

omit [NumberField F] in
/-- At an infinite place, a matrix whose powers lie in a compact set has trace of norm at
most the size of the matrix. -/
theorem norm_trace_le_card_of_compact (w : InfinitePlace F) {A : Matrix n n w.Completion}
    {S : Set (Matrix n n w.Completion)} (hS : IsCompact S) (hA : ∀ k : ℕ, A ^ k ∈ S) :
    ‖A.trace‖ ≤ Fintype.card n := by
  obtain ⟨B, hB⟩ := (isCompact_entries hS).isBounded.exists_norm_le
  let φ := NumberField.InfinitePlace.Completion.extensionEmbedding w
  have hφ : ∀ x, ‖φ x‖ = ‖x‖ :=
    (NumberField.InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
      (map_zero φ)
  have h := norm_trace_le_card (A := A.map φ) (B := B) (fun k i j => by
    rw [← Matrix.map_pow, Matrix.map_apply, hφ]
    exact hB _ (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, ⟨A ^ k, hA k, rfl⟩⟩⟩))
  rwa [← AddMonoidHom.map_trace, hφ] at h

omit [NumberField F] in
/-- The absolute value of an infinite place is the norm in its completion. -/
theorem norm_algebraMap_completion (w : InfinitePlace F) (x : F) :
    ‖algebraMap F w.Completion x‖ = w x :=
  NumberField.InfinitePlace.Completion.norm_coe w (WithAbs.toAbs _ x)

/-- The valuation of a finite place is the valuation in its completion. -/
theorem valued_algebraMap_completion (v : FinitePlace F) (x : F) :
    Valued.v (algebraMap F (FiniteCompletion F v) x) = v.valuation F x :=
  IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x

end Places

section NumberField

variable {F : Type u} [Field F] [NumberField F]

open IsDedekindDomain.HeightOneSpectrum in
/-- A nonzero integer clearing given denominators at finitely many finite places. -/
theorem exists_integer_valuation_le (S : Finset (FinitePlace F)) (m : ℕ) :
    ∃ d : NumberField.RingOfIntegers F, d ≠ 0 ∧
      ∀ v ∈ S, v.intValuation d ≤ WithZero.exp (-(m : ℤ)) := by
  classical
  have ha : ∀ v : FinitePlace F, ∃ a ∈ v.asIdeal, a ≠ 0 :=
    fun v => Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  choose a haI ha0 using ha
  refine ⟨∏ v ∈ S, a v ^ m, Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (ha0 v), ?_⟩
  intro v hv
  rw [intValuation_le_pow_iff_mem]
  obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem (fun v => a v ^ m) hv
  rw [hr]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (haI v) m)

open IsDedekindDomain.HeightOneSpectrum in
/-- Elements of a number field with bounded valuations at finitely many finite places,
integral at the other finite places, and bounded at all infinite places, form a finite
set. -/
theorem finite_of_valuation_bounds (S : Finset (FinitePlace F)) (m : ℕ) (c : ℝ) :
    {x : F | (∀ v ∈ S, v.valuation F x ≤ WithZero.exp (m : ℤ)) ∧
      (∀ v : FinitePlace F, v ∉ S → v.valuation F x ≤ 1) ∧
      ∀ w : InfinitePlace F, w x ≤ c}.Finite := by
  classical
  obtain ⟨d, hd0, hd⟩ := exists_integer_valuation_le S m
  set D : F := algebraMap (NumberField.RingOfIntegers F) F d
  have hD0 : D ≠ 0 := by
    simpa [D] using hd0
  set Bd : ℝ := ∑ φ : F →+* ℂ, ‖φ D‖
  have hfin := NumberField.Embeddings.finite_of_norm_le F ℂ (Bd * c)
  apply (hfin.preimage (f := fun x : F => D * x) (fun x _ y _ h => mul_left_cancel₀ hD0 h)).subset
  rintro x ⟨hS, hout, hinf⟩
  refine ⟨?_, fun φ => ?_⟩
  · have hint : ∀ v : FinitePlace F, v.valuation F (D * x) ≤ 1 := by
      intro v
      rw [map_mul]
      have hDv : v.valuation F D = v.intValuation d := valuation_of_algebraMap v d
      by_cases hv : v ∈ S
      · calc v.valuation F D * v.valuation F x
            ≤ WithZero.exp (-(m : ℤ)) * WithZero.exp (m : ℤ) := by
              rw [hDv]
              exact mul_le_mul' (hd v hv) (hS v hv)
          _ = 1 := by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
      · calc v.valuation F D * v.valuation F x ≤ 1 * 1 := by
              rw [hDv]
              exact mul_le_mul' (intValuation_le_one v d) (hout v hv)
          _ = 1 := one_mul 1
    obtain ⟨r, hr⟩ := mem_integers_of_valuation_le_one F (D * x) hint
    show IsIntegral ℤ (D * x)
    rw [← hr]
    exact NumberField.RingOfIntegers.isIntegral_coe r
  · have hc : ‖φ x‖ ≤ c := by
      rw [← NumberField.InfinitePlace.apply]
      exact hinf _
    have hBd : ‖φ D‖ ≤ Bd :=
      Finset.single_le_sum (f := fun φ : F →+* ℂ => ‖φ D‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ φ)
    show ‖φ (D * x)‖ ≤ Bd * c
    rw [map_mul, norm_mul]
    exact mul_le_mul hBd hc (norm_nonneg _) ((norm_nonneg _).trans hBd)

/-- Elements of a number field lying in given compact sets at the places of `V`, integral at
the finite places outside `V` and bounded at the infinite places outside `V`, form a finite
set. -/
theorem finite_of_compact_bounds (V : Finset (Place F)) (E : ∀ v : Place F, Set (AtPlace F v))
    (hE : ∀ v ∈ V, IsCompact (E v)) (c : ℝ) :
    {x : F | (∀ v ∈ V, algebraMap F (AtPlace F v) x ∈ E v) ∧
      (∀ v : FinitePlace F, Sum.inr v ∉ V → v.valuation F x ≤ 1) ∧
      (∀ w : InfinitePlace F, Sum.inl w ∉ V → w x ≤ c)}.Finite := by
  classical
  -- valuative bounds at the finite places of `V`
  have hfinV : ∀ v : FinitePlace F, Sum.inr v ∈ V → ∃ m : ℕ, ∀ y : FiniteCompletion F v,
      y ∈ E (Sum.inr v) → Valued.v y ≤ WithZero.exp (m : ℤ) := by
    intro v hv
    let := FiniteCompletion.valuativeRel v
    have := FiniteCompletion.isNonarchimedeanLocalField v
    have hc : @IsCompact (FiniteCompletion F v) _ (E (Sum.inr v)) := hE _ hv
    obtain ⟨b, hb, hbd⟩ :=
      Langlands.AlgebraicGeometry.PointTopology.IsCompact.exists_valuative_bound hc
    have hb0 : (Valued.v b : WithZero (Multiplicative ℤ)) ≠ 0 := by simpa using hb
    refine ⟨(WithZero.log (Valued.v b)).toNat, fun y hy => ?_⟩
    calc Valued.v y ≤ Valued.v b := (FiniteCompletion.valuativeRel_vle v _ _).mp (hbd y hy)
      _ = WithZero.exp (WithZero.log (Valued.v b)) := (WithZero.exp_log hb0).symm
      _ ≤ WithZero.exp ((WithZero.log (Valued.v b)).toNat : ℤ) :=
          WithZero.exp_le_exp.mpr (Int.self_le_toNat _)
  -- norm bounds at the infinite places of `V`
  have hinfV : ∀ w : InfinitePlace F, Sum.inl w ∈ V → ∃ B : ℝ, ∀ y : w.Completion,
      y ∈ E (Sum.inl w) → ‖y‖ ≤ B := by
    intro w hw
    have hc : @IsCompact w.Completion _ (E (Sum.inl w)) := hE _ hw
    exact hc.isBounded.exists_norm_le
  choose! mv hmv using hfinV
  choose! Bw hBw using hinfV
  let S : Finset (FinitePlace F) := V.preimage Sum.inr Sum.inr_injective.injOn
  let m : ℕ := ∑ v ∈ S, mv v
  let c' : ℝ := |c| + ∑ w : InfinitePlace F, |Bw w|
  apply (finite_of_valuation_bounds S m c').subset
  rintro x ⟨hV, hout, hinf⟩
  refine ⟨fun v hv => ?_, fun v hv => hout v (by simpa [S] using hv), fun w => ?_⟩
  · have hvV : Sum.inr v ∈ V := by simpa [S] using hv
    rw [← valued_algebraMap_completion]
    calc Valued.v (algebraMap F (FiniteCompletion F v) x) ≤ WithZero.exp (mv v : ℤ) :=
          hmv v hvV _ (hV _ hvV)
      _ ≤ WithZero.exp (m : ℤ) := by
          apply WithZero.exp_le_exp.mpr
          exact_mod_cast Finset.single_le_sum (f := mv) (fun _ _ => Nat.zero_le _) hv
  · have hsum : |Bw w| ≤ ∑ w : InfinitePlace F, |Bw w| :=
      Finset.single_le_sum (f := fun w => |Bw w|) (fun _ _ => abs_nonneg _) (Finset.mem_univ w)
    by_cases hw : Sum.inl w ∈ V
    · have h := hBw w hw _ (hV _ hw)
      change ‖algebraMap F w.Completion x‖ ≤ Bw w at h
      rw [norm_algebraMap_completion] at h
      have := le_abs_self (Bw w)
      have := abs_nonneg c
      linarith
    · have h := hinf w hw
      have := le_abs_self c
      have : 0 ≤ ∑ w : InfinitePlace F, |Bw w| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith

end NumberField

section Semisimple

variable {F : Type u} [Field F] [NumberField F] {ι : Type} [Fintype ι] [DecidableEq ι]

open Langlands.GroupScheme.Lie in
/-- Two members of a commuting family of geometrically semisimple rational matrices are equal
if all trace forms from the algebra generated by the family agree on them. -/
theorem eq_of_trace_mul_sub {Z : Set (Matrix ι ι F)}
    (hcomm : ∀ z ∈ Z, ∀ y ∈ Z, Commute z y)
    (hss : ∀ z ∈ Z, IsGeometricallySemisimpleMatrix z)
    {z y : Matrix ι ι F} (hz : z ∈ Z) (hy : y ∈ Z)
    (h : ∀ B ∈ Algebra.adjoin F Z, (B * (z - y)).trace = 0) : z = y := by
  have hD : z - y ∈ Algebra.adjoin F Z :=
    sub_mem (Algebra.subset_adjoin hz) (Algebra.subset_adjoin hy)
  have hnil : IsNilpotent (z - y) := by
    apply AdelicCentralFiniteness.isNilpotent_of_trace_pow
    intro n
    rw [pow_succ]
    exact h _ (pow_mem hD n)
  let f := algebraMap F (AlgebraicClosure F)
  have hcomm' : Commute (Matrix.toLin' (z.map f)) (Matrix.toLin' (y.map f)) :=
    ((hcomm z hz y hy).map f.mapMatrix).map Matrix.toLinAlgEquiv'
  have hsemi : IsGeometricallySemisimpleMatrix (z - y) := by
    unfold IsGeometricallySemisimpleMatrix
    rw [Matrix.map_sub _ (map_sub (algebraMap F (AlgebraicClosure F))), map_sub]
    exact Module.End.IsSemisimple.sub_of_commute hcomm' (hss z hz) (hss y hy)
  exact sub_eq_zero.mp (hsemi.eq_zero_of_isNilpotent hnil)

open Langlands.GroupScheme.Lie in
/-- Let `M` be a matrix representation of a group, commuting and geometrically semisimple on
a subgroup `Γ`. If, for every `y ∈ Γ`, the traces of `M (y * z)` with `z ∈ R ⊆ Γ` take only
finitely many values, then `M` takes only finitely many values on `R`. -/
theorem finite_image_of_finite_traces {P : Type*} [Group P] (Γ : Subgroup P)
    (M : P →* GL ι F)
    (hcomm : ∀ z ∈ Γ, ∀ y ∈ Γ, Commute (M z : Matrix ι ι F) (M y))
    (hss : ∀ z ∈ Γ, IsGeometricallySemisimpleMatrix (M z : Matrix ι ι F))
    (R : Set P) (hR : R ⊆ Γ)
    (htr : ∀ y ∈ Γ, {x : F | ∃ z ∈ R, (M (y * z) : Matrix ι ι F).trace = x}.Finite) :
    ((fun z => (M z : Matrix ι ι F)) '' R).Finite := by
  classical
  let Γm : Submonoid (Matrix ι ι F) :=
    Γ.toSubmonoid.map ((Units.coeHom (Matrix ι ι F)).comp M)
  let Z : Set (Matrix ι ι F) := Γm
  have hmemZ : ∀ X, X ∈ Z ↔ ∃ z ∈ Γ, (M z : Matrix ι ι F) = X := fun X => by
    simp [Z, Γm]
  have hcommZ : ∀ X ∈ Z, ∀ Y ∈ Z, Commute X Y := by
    intro X hX Y hY
    obtain ⟨z, hz, rfl⟩ := (hmemZ X).mp hX
    obtain ⟨y, hy, rfl⟩ := (hmemZ Y).mp hY
    exact hcomm z hz y hy
  have hssZ : ∀ X ∈ Z, IsGeometricallySemisimpleMatrix X := by
    intro X hX
    obtain ⟨z, hz, rfl⟩ := (hmemZ X).mp hX
    exact hss z hz
  have hadj : Subalgebra.toSubmodule (Algebra.adjoin F Z) = Submodule.span F Z := by
    rw [Algebra.adjoin_eq_span, Submonoid.closure_eq Γm]
  obtain ⟨b, hbZ, hbspan, hbli⟩ := exists_linearIndependent F Z
  have hbfin : b.Finite := hbli.setFinite
  have : Finite b := hbfin.to_subtype
  have hy : ∀ B : b, ∃ y ∈ Γ, (M y : Matrix ι ι F) = B := fun B => (hmemZ B).mp (hbZ B.2)
  choose y hyΓ hyM using hy
  let ψ : Matrix ι ι F → (b → F) := fun X B => ((B : Matrix ι ι F) * X).trace
  have hinj : Set.InjOn ψ ((fun z => (M z : Matrix ι ι F)) '' R) := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ hzw
    apply eq_of_trace_mul_sub hcommZ hssZ ((hmemZ _).mpr ⟨z, hR hz, rfl⟩)
      ((hmemZ _).mpr ⟨w, hR hw, rfl⟩)
    intro C hC
    let L : Matrix ι ι F →ₗ[F] F :=
      (Matrix.traceLinearMap ι F F).comp
        (LinearMap.mulRight F ((M z : Matrix ι ι F) - M w))
    have hle : Submodule.span F b ≤ LinearMap.ker L := by
      rw [Submodule.span_le]
      intro B hB
      change ((B : Matrix ι ι F) * ((M z : Matrix ι ι F) - M w)).trace = 0
      rw [mul_sub, Matrix.trace_sub, sub_eq_zero]
      exact congrFun hzw ⟨B, hB⟩
    have hCmem : C ∈ Submodule.span F b := by
      rw [hbspan, ← hadj]
      exact hC
    exact hle hCmem
  apply Set.Finite.of_finite_image _ hinj
  apply (Set.Finite.pi (t := fun B : b => {x : F | ∃ z ∈ R, (M (y B * z) : Matrix ι ι F).trace = x})
    (fun B => htr _ (hyΓ B))).subset
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ B _
  refine ⟨z, hz, ?_⟩
  change (M (y B * z) : Matrix ι ι F).trace = ((B : Matrix ι ι F) * M z).trace
  rw [map_mul, Units.val_mul, hyM]

end Semisimple

end Langlands.Stabilization.Geometric.TranslateFiniteness
