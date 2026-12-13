import Langlands.Representation.RealReductive.CentralRegularSubspace
import Langlands.Representation.RealReductive.ChamberFunctionFiniteness
import Langlands.Representation.RealReductive.InductionUnitarity
import Langlands.Representation.RealReductive.SmoothCompactRightAverage
import Langlands.Representation.Unitary.FiniteIsotypicAdmissibility
import Langlands.Representation.Archimedean.CompactIsotypicProjection

/-! # Admissibility of the closed central regular model -/

noncomputable section

set_option autoImplicit false

open Filter Matrix MeasureTheory Set
open Langlands.Analysis Langlands.Archimedean
open scoped BigOperators Matrix

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [R1Space G]
  (R : RealReductiveGroup 𝔸 G)

local instance centralAdmissibilityNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance centralAdmissibilityNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
local instance centralAdmissibilityExpCharts : ChartedSpace R.lieAlgebra G := R.expChartedSpace

attribute [local instance] maximalCompactMeasurableSpace maximalCompactBorelSpace
  isInvInvariant_maximalCompactHaar

local notation "S" => R.smoothScalarFunctions
local notation "K" => R.maximalCompact
local notation "T" => R.smoothScalarBiTranslate
local notation "D" => R.smoothScalarRightEnveloping

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [SigmaFinite μ]
  [μ.IsMulRightInvariant] [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]

local notation "E" => Lp ℂ 2 μ
local notation "π" => rightRegularL2Action μ

private theorem exists_finite_matrix_span {L : Type*} {d : ℕ} (a : L → Matrix (Fin d) (Fin d) ℂ) :
    ∃ (m : ℕ) (k : Fin m → L) (c : L → Fin m → ℂ), ∀ l, a l = ∑ i, c l i • a (k i) := by
  classical
  obtain ⟨s, hs, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range a)).mp
    (IsNoetherian.noetherian (Submodule.span ℂ (Set.range a)))
  let e : s ≃ Fin s.card := (Fintype.equivFin s).trans (finCongr (Fintype.card_coe s))
  choose k hk using fun i : s => hs i.property
  let b (i : Fin s.card) := k (e.symm i)
  have hrange : Set.range (a ∘ b) = (s : Set (Matrix (Fin d) (Fin d) ℂ)) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      rw [Function.comp_apply, show a (b i) = (e.symm i).val from hk _]
      exact (e.symm i).property
    · intro hx
      let i : s := ⟨x, hx⟩
      refine ⟨e i, ?_⟩
      change a (k (e.symm (e i))) = x
      rw [e.symm_apply_apply, hk i]
  have hrep (l : L) : ∃ c : Fin s.card → ℂ, a l = ∑ i, c i • a (b i) := by
    have hmem : a l ∈ Submodule.span ℂ (Set.range (a ∘ b)) := by
      rw [hrange, ← hspan]
      exact Submodule.subset_span ⟨l, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
    exact ⟨c, hc.symm⟩
  choose c hc using hrep
  exact ⟨_, b, c, hc⟩

omit [R1Space G] [μ.IsHaarMeasure] [SigmaFinite μ] [μ.InnerRegularCompactLTTop]
  [IsLocallyFiniteMeasure μ] in
private theorem isotypic_right_relation {d m : ℕ}
    (τ : K →* Matrix (Fin d) (Fin d) ℂ) (k : Fin m → K) (l : K) (c : Fin m → ℂ)
    (hc : τ l = ∑ i, c i • τ (k i))
    {x : E} (hx : x ∈ isotypicSubspace (π) K d τ) :
    (π) (l : G) x = ∑ i, c i • (π) (k i : G) x := by
  let L : E →L[ℂ] E := (π) (l : G) - ∑ i, c i • (π) (k i : G)
  have hle : isotypicSubspace (π) K d τ ≤ L.ker := by
    refine Submodule.topologicalClosure_minimal _ (iSup₂_le fun F hF => ?_) L.isClosed_ker
    rintro _ ⟨z, rfl⟩
    change (π) (l : G) (F z) - (∑ i, c i • (π) (k i : G)) (F z) = 0
    have hsum : τ l *ᵥ z = ∑ i, c i • (τ (k i) *ᵥ z) := by
      let ev := (LinearMap.applyₗ z).comp Matrix.toLinAlgEquiv'.toLinearMap
      have hEval (M : Matrix (Fin d) (Fin d) ℂ) : ev M = M *ᵥ z :=
        Matrix.toLinAlgEquiv'_apply _ _
      have h := congrArg ev hc
      rw [map_sum] at h
      simpa only [map_smul, hEval, Matrix.smul_mulVec] using h
    have hF' (a : K) : F (τ a *ᵥ z) = (π) (a : G) (F z) := hF a z
    simp only [_root_.sum_apply, _root_.smul_apply, sub_eq_zero, ← hF', hsum, map_sum, map_smul]
  have hzero : L x = 0 := LinearMap.mem_ker.mp (hle hx)
  exact sub_eq_zero.mp (by
    simpa only [L, _root_.sub_apply, _root_.sum_apply, _root_.smul_apply] using hzero)

omit [R1Space G] [SigmaFinite μ] [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ] in
private theorem right_relation_of_L2 (f : S) (hf : MemLp (f : G → ℂ) 2 μ)
    {m : ℕ} (k : Fin m → K) (c : Fin m → ℂ) (l : K)
    (h : (π) (l : G) (hf.toLp f) = ∑ i, c i • (π) (k i : G) (hf.toLp f)) :
    T 1 (l : G) f = ∑ i, c i • T 1 (k i : G) f := by
  let f₀ : R.smoothScalarL2 μ := ⟨f, hf⟩
  have hL (b : K) : ∃ q : R.smoothScalarL2 μ,
      (q : S) = T 1 (b : G) f ∧ R.smoothScalarToLp μ q = (π) (b : G) (hf.toLp f) := by
    obtain ⟨hq, he⟩ := R.toLp_smoothScalarRightTranslate μ f hf (b : G)
    exact ⟨⟨_, hq⟩, rfl, he⟩
  obtain ⟨u, huc, hu⟩ := hL l
  choose q hqc hq using fun i : Fin m => hL (k i)
  let v : R.smoothScalarL2 μ := ∑ i, c i • q i
  have he : R.smoothScalarToLp μ u = R.smoothScalarToLp μ v := by
    rw [hu, h]
    simp only [v, map_sum, map_smul, hq]
  have hae : ((u : S) : G → ℂ) =ᵐ[μ] ((v : S) : G → ℂ) :=
    (MemLp.coeFn_toLp u.property).symm.trans
      ((EventuallyEq.of_eq (congrArg (fun w : E => (w : G → ℂ)) he)).trans
        (MemLp.coeFn_toLp v.property))
  have hEq : (u : S) = (v : S) :=
    Subtype.ext (Measure.eq_of_ae_eq hae (u : S).property.continuous (v : S).property.continuous)
  simpa only [v, Submodule.coe_sum, Submodule.coe_smul, huc, hqc] using hEq

set_option maxHeartbeats 1500000 in
omit [R1Space G] [BorelSpace G] [μ.IsHaarMeasure] [SigmaFinite μ] [μ.IsMulRightInvariant]
  [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ] in
private theorem finite_centralRegularWithRightRelations (P : ParabolicPair R)
    (A : Ideal R.envelopingCenter) (hA : Module.Finite ℂ (R.envelopingCenter ⧸ A))
    (hP : P.IsMinimal) (hR : R.IsInnerType) {n m : ℕ}
    (k : Fin n → K) (c : K → Fin n → ℂ) (b : Fin m → K) (r : K → Fin m → ℂ)
    (V : Submodule ℂ S) (hleft : V ≤ R.centralRegularSmoothSpace μ A k c)
    (hright : ∀ (f : V) (l : K), T 1 (l : G) (f : S) = ∑ i, r l i • T 1 (b i : G) (f : S)) :
    FiniteDimensional ℂ V := by
  classical
  let e := (Fintype.equivFin (Fin n × Fin m)).symm
  let a (j : Fin (Fintype.card (Fin n × Fin m))) : K × K :=
    (k (e j).1, b (e j).2)
  apply P.chamberFunctionFiniteness hP A hA V _ a
  · intro f z hz
    let F := ((f : S) : G → ℂ)
    let hf := (f : S).property
    let B := compactTranslateSmoothInclusion (R := R) (f := F) hf
    change ∀ w : compactTranslateSpace R F, D z.val (B w) = 0
    have hC := ((R.mem_centralRegularSmoothSpace μ A k c (f : S)).mp (hleft f.property)).2.1 z hz
    have hle : compactTranslateSpace R F ≤ (LinearMap.ker (D z.val)).map (S).subtype := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨a, b⟩, rfl⟩
      refine ⟨T (a : G) (b : G) (f : S), ?_, rfl⟩
      change D z.val (T (a : G) (b : G) (f : S)) = 0
      rw [R.smoothCentralBitranslation hR, hC, map_zero]
    intro w
    obtain ⟨q, hq, hqw⟩ := hle w.property
    change D z.val q = 0 at hq
    exact (Subtype.ext hqw : q = B w) ▸ hq
  · intro l
    refine ⟨fun j => c l.1 (e j).1 * r l.2 (e j).2, fun f => ?_⟩
    have hl := ((R.mem_centralRegularSmoothSpace μ A k c (f : S)).mp (hleft f.property)).2.2
    have hcomp (a b : K) : T (a : G) (b : G) (f : S) = T (a : G) 1 (T 1 (b : G) (f : S)) := by
      apply Subtype.ext
      funext g
      simp [mul_assoc]
    have hcomm (a b : K) :
        T (a : G) 1 (T 1 (b : G) (f : S)) = T 1 (b : G) (T (a : G) 1 (f : S)) := by
      apply Subtype.ext
      funext g
      simp [mul_assoc]
    let M (p : Fin n × Fin m) :=
      (c l.1 p.1 * r l.2 p.2) • T (k p.1 : G) (b p.2 : G) (f : S)
    have h := calc
      T (l.1 : G) (l.2 : G) (f : S) =
          ∑ i, ∑ j, (c l.1 i * r l.2 j) • T (k i : G) (b j : G) (f : S) := by
        rw [hcomp, hcomm, hl l.1, map_sum]
        simp only [map_smul, ← hcomm, hright f l.2, map_sum, Finset.smul_sum, smul_smul, ← hcomp]
      _ = ∑ p, M p := (Fintype.sum_prod_type M).symm
      _ = ∑ j, (c l.1 (e j).1 * r l.2 (e j).2) • T ((a j).1 : G) ((a j).2 : G) (f : S) :=
        (Fintype.sum_equiv e _ M fun _ => rfl).symm
    have hcoe (a b : G) : (T a b (f : S) : G → ℂ) = biTranslate a b ((f : S) : G → ℂ) := rfl
    simpa only [Submodule.coe_sum, Submodule.coe_smul, hcoe] using
      congrArg (fun w : S => (w : G → ℂ)) h

set_option maxHeartbeats 1500000 in
omit [μ.IsHaarMeasure] in
private theorem smooth_average_mem_and_toLp
    (A : Ideal R.envelopingCenter) {n : ℕ} (k : Fin n → K) (c : K → Fin n → ℂ)
    (hR : R.IsInnerType) (u : C(K, ℂ)) (j : C(K, G))
    (f : R.centralRegularSmoothSpace μ A k c) :
    ∃ (F : R.centralRegularSmoothSpace μ A k c),
      (F : S) = R.smoothScalarRightAverage R.maximalCompactHaar u j (f : S) ∧
      R.centralRegularSmoothToLp μ A k c F =
        ∫ s, u s • (π) (j s) (R.centralRegularSmoothToLp μ A k c f) ∂R.maximalCompactHaar := by
  let F : S := R.smoothScalarRightAverage R.maximalCompactHaar u j (f : S)
  obtain ⟨hf, hz, hk⟩ := (R.mem_centralRegularSmoothSpace μ A k c (f : S)).mp f.property
  obtain ⟨hF, hFp⟩ := R.smoothCompactRightAverage R.maximalCompactHaar u j μ (f : S) hf
  have hleft (l : K) : T (l : G) 1 F = ∑ i, c l i • T (k i : G) 1 F := by
    apply Subtype.ext
    funext g
    let B (b : K) (s : K) := u s • ((f : S) : G → ℂ) (((b : G) * g) * j s)
    have hi (b : K) : Integrable (B b) R.maximalCompactHaar :=
      (u.continuous.smul ((f : S).property.continuous.comp
        (continuous_const.mul j.continuous))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hpt (s : K) : ((f : S) : G → ℂ) (((l : G) * g) * j s) =
        ∑ i, c l i • ((f : S) : G → ℂ) (((k i : G) * g) * j s) := by
      simpa [mul_assoc] using congrArg (fun F : S => (F : G → ℂ) (g * j s)) (hk l)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Pi.smul_apply, Finset.sum_apply,
      smoothScalarBiTranslate_apply, mul_one, F, smoothScalarRightAverage_apply]
    change (∫ s, B l s ∂R.maximalCompactHaar) =
      ∑ i, c l i • ∫ s, B (k i) s ∂R.maximalCompactHaar
    calc
      _ = ∫ s, ∑ i, c l i • B (k i) s ∂R.maximalCompactHaar := by
        apply integral_congr_ae
        exact Eventually.of_forall fun s => by
          dsimp only [B]
          rw [hpt s, Finset.smul_sum]
          exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
      _ = _ := by
        have h := integral_finsetSum (f := fun i s => c l i • B (k i) s) Finset.univ
          (fun i _ => (hi (k i)).smul (c l i))
        rw [h]
        simp only [integral_smul]
  have hf' : F ∈ R.centralRegularSmoothSpace μ A k c :=
    (R.mem_centralRegularSmoothSpace μ A k c _).mpr
      ⟨hF, fun z hz' => R.smoothScalarRightAverage_center_eq_zero R.maximalCompactHaar u j hR (hz z hz'),
        hleft⟩
  exact ⟨⟨F, hf'⟩, rfl, hFp⟩

/-- The regular model with prescribed left compact data and a cofinite
central annihilator is admissible. -/
def CentralRegularAdmissibilityStatement (P : ParabolicPair R)
    (A : Ideal R.envelopingCenter) {n : ℕ} (k : Fin n → K) (c : K → Fin n → ℂ) : Prop :=
  have := ‹μ.IsHaarMeasure›;
  have := ‹SigmaFinite μ›;
  P.IsMinimal → Module.Finite ℂ (R.envelopingCenter ⧸ A) → ∀ hR : R.IsInnerType,
    IsAdmissibleLC (R.centralRegularRepresentation μ A k c hR).action K

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6200000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem centralRegularAdmissibility (P : ParabolicPair R)
    (A : Ideal R.envelopingCenter) {n : ℕ} (k : Fin n → K) (c : K → Fin n → ℂ) :
    CentralRegularAdmissibilityStatement R μ P A k c := by
  classical
  intro hP hA hR
  let σ := R.centralRegularRepresentation μ A k c hR
  let W := R.centralRegularSubspace μ A k c
  let J : σ.Space →ₗᵢ[ℂ] E := W.subtypeₗᵢ
  change Langlands.Archimedean.IsAdmissible σ.action K
  apply finiteIsotypicAdmissibility σ.action K (R.centralRegularSubspace_isUnitary μ A k c hR).1
    (fun x => σ.continuous_action.comp (continuous_id.prodMk continuous_const))
  intro d τ hτ hτunit hτirr
  obtain ⟨m, b, r, hr⟩ := exists_finite_matrix_span τ
  let V₀ := R.centralRegularSmoothSpace μ A k c
  let V : Submodule ℂ S := V₀ ⊓
    ⨅ l : K, LinearMap.ker (T 1 (l : G) - ∑ i, r l i • T 1 (b i : G))
  have hright (f : V) (l : K) :
      T 1 (l : G) (f : S) = ∑ i, r l i • T 1 (b i : G) (f : S) := by
    have h := (Submodule.mem_iInf _).mp f.property.2 l
    have hz : (T 1 (l : G) - ∑ i, r l i • T 1 (b i : G)) (f : S) = 0 := h
    change T 1 (l : G) (f : S) - (∑ i, r l i • T 1 (b i : G)) (f : S) = 0 at hz
    exact (sub_eq_zero.mp hz).trans (by simp only [LinearMap.sum_apply, LinearMap.smul_apply])
  let : FiniteDimensional ℂ V :=
    R.finite_centralRegularWithRightRelations μ P A hA hP hR k c b r V inf_le_left hright
  let hle : V ≤ V₀ := inf_le_left
  let L := (R.centralRegularSmoothToLp μ A k c).comp (Submodule.inclusion hle)
  let Q := L.range
  let : FiniteDimensional ℂ Q := by
    change FiniteDimensional ℂ (LinearMap.range L)
    exact LinearMap.finiteDimensional_range («K» := ℂ) (V := ↥V) L
  let u := isotypicWeight τ hτ
  let j : C(K, G) := ⟨Subtype.val, continuous_subtype_val⟩
  have hπc : Continuous fun p : K × E => (π) (p.1 : G) p.2 :=
    (isContinuousRepresentation_rightRegularL2Action μ).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hσc : Continuous fun p : K × σ.Space => σ.action (p.1 : G) p.2 :=
    σ.continuous_action.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  let projection := compactAverage R.maximalCompactHaar (A := fun l : K => (π) (l : G)) hπc u
  let projectionσ := compactAverage R.maximalCompactHaar (A := fun l : K => σ.action (l : G)) hσc u
  have hProjection : projection = (isotypicSubspace (π) K d τ).starProjection :=
    compactAverage_isotypicWeight (π) K R.maximalCompactHaar hπc τ
      (fun l x y => inner_compactRightRegular μ (l : G) x y) hτ hτunit hτirr
  have hProjectionσ : projectionσ = (isotypicSubspace σ.action K d τ).starProjection :=
    compactAverage_isotypicWeight σ.action K R.maximalCompactHaar hσc τ
      (fun l => (R.centralRegularSubspace_isUnitary μ A k c hR).1 (l : G)) hτ hτunit hτirr
  have hQ (f : V₀) : projection (R.centralRegularSmoothToLp μ A k c f) ∈ Q := by
    obtain ⟨F, -, hFp⟩ := R.smooth_average_mem_and_toLp μ A k c hR u j f
    have hF := ((R.mem_centralRegularSmoothSpace μ A k c (F : S)).mp F.property).1
    have hFp' : hF.toLp _ = projection (R.centralRegularSmoothToLp μ A k c f) := hFp
    have hFτ : hF.toLp _ ∈ isotypicSubspace (π) K d τ := by
      rw [hFp', hProjection]
      exact Submodule.starProjection_apply_mem _ _
    have hFr (l : K) : T 1 (l : G) (F : S) = ∑ i, r l i • T 1 (b i : G) (F : S) :=
      R.right_relation_of_L2 μ (F : S) hF b (r l) l
        (R.isotypic_right_relation μ τ b l (r l) (hr l) hFτ)
    let f' : V := ⟨F, F.property, (Submodule.mem_iInf _).mpr fun l => by
      change T 1 (l : G) (F : S) - (∑ i, r l i • T 1 (b i : G)) (F : S) = 0
      rw [hFr l]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, sub_self]⟩
    exact ⟨f', hFp'⟩
  have hclos (x : W) : projection (x : E) ∈ Q := by
    have hsub : ((R.centralRegularSmoothToLp μ A k c).range : Set E) ⊆
        projection ⁻¹' (Q : Set E) := by
      rintro _ ⟨f, rfl⟩
      exact hQ f
    exact closure_minimal hsub
      ((Submodule.closed_of_finiteDimensional Q).preimage projection.continuous) x.property
  have hI (x : σ.Space) : J (projectionσ x) = projection (J x) := by
    have hInt : Integrable (fun l : K => u l • σ.action (l : G) x) R.maximalCompactHaar :=
      (u.continuous.smul (hσc.comp (continuous_id.prodMk continuous_const)))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [compactAverage_apply, compactAverage_apply]
    exact (J.toContinuousLinearMap.integral_comp_comm hInt).symm.trans
      (integral_congr_ae (Eventually.of_forall fun l => by
        change J (u l • σ.action (l : G) x) = u l • (π) (l : G) (J x)
        exact J.map_smul (u l) (σ.action (l : G) x)))
  let J' : isotypicSubspace σ.action K d τ →ₗ[ℂ] Q :=
    (J.toLinearMap.comp (isotypicSubspace σ.action K d τ).subtype).codRestrict Q (fun x => by
      change J x.val ∈ Q
      have hx : projectionσ x.val = x.val := by rw [hProjectionσ, Submodule.starProjection_eq_self_iff.mpr x.property]
      rw [← hx, hI]
      exact hclos x.val)
  refine FiniteDimensional.of_injective J' (fun x y h => Subtype.ext (J.injective ?_))
  exact congrArg (fun z : Q => (z : E)) h

end Langlands.RealReductive.RealReductiveGroup
