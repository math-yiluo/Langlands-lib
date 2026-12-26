import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalGrowth

/-! # Growth of the Levi component along the opposite radical -/

noncomputable section

open Filter Function Langlands.Algebra Langlands.Archimedean Langlands.LinearLieGroup
open scoped Matrix _root_.Topology

/-- In a finite-dimensional normed space, the component in the first of two disjoint
subspaces is bounded by the sum. -/
theorem Submodule.exists_norm_le_mul_norm_add_of_disjoint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {A B : Submodule ℝ E} (h : Disjoint A B) :
    ∃ C > (0 : ℝ), ∀ a ∈ A, ∀ b ∈ B, ‖a‖ ≤ C * ‖a + b‖ := by
  let f : (A × B) →ₗ[ℝ] E := A.subtype.coprod B.subtype
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    have hab' : (a : E) + b = 0 := hab
    have ha : (a : E) ∈ B := by
      rw [eq_neg_of_add_eq_zero_left hab']
      exact B.neg_mem b.2
    have ha0 : (a : E) = 0 := (Submodule.disjoint_def.mp h) a a.2 ha
    have hb0 : (b : E) = 0 := by rw [ha0, zero_add] at hab'; exact hab'
    exact Prod.ext (Subtype.ext ha0) (Subtype.ext hb0)
  let e := LinearEquiv.ofInjective f hf
  let g : LinearMap.range f →ₗ[ℝ] E := A.subtype ∘ₗ LinearMap.fst ℝ A B ∘ₗ e.symm.toLinearMap
  let g' := LinearMap.toContinuousLinearMap g
  refine ⟨‖g'‖ + 1, by positivity, fun a ha b hb => ?_⟩
  have hx : (a + b : E) ∈ LinearMap.range f := ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  have hsymm : e.symm ⟨a + b, hx⟩ = (⟨a, ha⟩, ⟨b, hb⟩) :=
    (LinearEquiv.symm_apply_eq e).mpr (Subtype.ext rfl)
  have hg : g' ⟨a + b, hx⟩ = a := by
    change ((e.symm ⟨a + b, hx⟩).1 : E) = a
    rw [hsymm]
  have hnorm : ‖(⟨a + b, hx⟩ : LinearMap.range f)‖ = ‖a + b‖ := rfl
  calc ‖a‖ = ‖g' ⟨a + b, hx⟩‖ := by rw [hg]
    _ ≤ ‖g'‖ * ‖(⟨a + b, hx⟩ : LinearMap.range f)‖ := g'.le_opNorm _
    _ ≤ (‖g'‖ + 1) * ‖a + b‖ := by
      rw [hnorm]
      gcongr
      linarith

namespace Langlands.RealReductive.ParabolicPair

open Langlands.HarmonicAnalysis.UnitConjugation

open private continuous_ad_eval oppositeTraceLinear oppositeTraceEquiv oppositeTrace_inducing_ad
  oppositeAdCompression oppositeAdCompression_det from
  Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalGrowth

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local notation "N̄" => P.coverNbar (MonoidHom.id G)
local notation "Q" => P.oppositePair
local notation "V" => P.oppositePair.nilradical
local notation "U" => P.nilradical
local notation "K" => R.maximalCompact

/-- The adjoint action of the nilradical subgroup moves an element of the Levi
algebra only by an element of the nilradical. -/
theorem ad_sub_mem_nilradical_of_mem_leviLie {X : 𝔸} (hX : X ∈ P.leviLie) {n : G}
    (hn : n ∈ P.nilradicalSubgroup) : R.ad n X - X ∈ P.nilradical := by
  rw [P.nilradical_eq_lieAlgebra_inf_contractionSpace]
  have hXl := (P.mem_leviLie.mp hX).1
  have hl : R.ad n X ∈ R.lieAlgebra := by
    simpa only [R.coe_adjoint_apply, R.ad_apply] using (R.adjoint n ⟨X, hXl⟩).property
  refine ⟨R.lieAlgebra.sub_mem hl hXl, ?_⟩
  let q := P.regularUnit
  let u := R.toUnits n
  have hu : u ∈ P.contractUnits := P.toUnits_mem_contractUnits_of_mem_nilradicalSubgroup hn
  have hlim := (mem_contractionSubgroup.mp hu).2
  have hcont : Continuous (fun a : 𝔸ˣ => unitConjugation a X) := by
    simp_rw [unitConjugation_apply]
    exact (Units.continuous_val.mul continuous_const).mul Units.continuous_coe_inv
  have hfix (m : ℕ) : unitConjugation (q ^ m)⁻¹ X = X := by
    have hc : Commute (↑(q ^ m) : 𝔸) X := by
      rw [Units.val_pow_eq_pow_val]
      exact (P.commute_regularUnit_of_mem_leviLie hX).pow_left m
    exact unitConjugation_eq_self hc.units_inv_left
  change R.ad n X - X ∈ contractionSpace q
  rw [mem_contractionSpace]
  have h := (hcont.tendsto 1).comp hlim |>.sub_const X
  have he (m : ℕ) : unitConjugation (q ^ m)⁻¹ (R.ad n X - X) =
      unitConjugation (MulAut.conj (q ^ m)⁻¹ u) X - X := by
    rw [map_sub, hfix, R.ad_apply, ← unitConjugation_apply, unitConjugation_comp]
    congr 1
    calc
      _ = unitConjugation (MulAut.conj (q ^ m)⁻¹ u)
          (unitConjugation (q ^ m)⁻¹ X) := by
        rw [unitConjugation_comp]
        have hm : MulAut.conj (q ^ m)⁻¹ u * (q ^ m)⁻¹ = (q ^ m)⁻¹ * u := by
          rw [MulAut.conj_apply, mul_assoc, inv_inv, mul_inv_cancel, mul_one]
        rw [hm]
      _ = _ := by rw [hfix]
  have hzero : unitConjugation (1 : 𝔸ˣ) X - X = 0 := by simp
  rw [hzero] at h
  exact h.congr (fun m => (he m).symm)

/-- The trace form pairs the Levi algebra trivially with the nilradical. -/
theorem traceFormPairing_eq_zero_of_mem_leviLie {X Y : 𝔸} (hX : X ∈ P.leviLie)
    (hY : Y ∈ P.nilradical) : traceFormPairing ℝ 𝔸 X Y = 0 := by
  let q := P.regularUnit
  have hlim : Tendsto (fun m : ℕ => unitConjugation (q ^ m)⁻¹ Y) atTop (𝓝 0) :=
    mem_contractionSpace.mp (P.nilradical_le_contractionSpace hY)
  have hfix (m : ℕ) : unitConjugation (q ^ m)⁻¹ X = X := by
    have hc : Commute (↑(q ^ m) : 𝔸) X := by
      rw [Units.val_pow_eq_pow_val]
      exact (P.commute_regularUnit_of_mem_leviLie hX).pow_left m
    exact unitConjugation_eq_self hc.units_inv_left
  have he (m : ℕ) : traceFormPairing ℝ 𝔸 X Y =
      traceFormPairing ℝ 𝔸 X (unitConjugation (q ^ m)⁻¹ Y) := by
    have h := traceFormPairing_conj (F := ℝ) (q ^ m)⁻¹ X Y
    rw [← unitConjugation_apply, ← unitConjugation_apply, hfix] at h
    exact h.symm
  have hc : Continuous (traceFormPairing ℝ 𝔸 X) := LinearMap.continuous_of_finiteDimensional _
  have h := (hc.tendsto 0).comp hlim
  rw [map_zero] at h
  exact tendsto_nhds_unique (tendsto_const_nhds.congr he) h

/-- The Levi algebra meets the nilradical trivially. -/
theorem disjoint_leviLie_nilradical : Disjoint P.leviLie P.nilradical := by
  rw [Submodule.disjoint_def]
  intro X hl hn
  exact eq_zero_of_involutionTraceForm_self R (P.involutionTraceForm_nilradical_leviLie hn hl)

/-- The Levi subgroup preserves the Levi algebra under the adjoint action. -/
theorem ad_mem_leviLie_of_mem_leviSubgroup {z : G} (hz : z ∈ P.leviSubgroup) {X : 𝔸}
    (hX : X ∈ P.leviLie) : R.ad z X ∈ P.leviLie := by
  obtain ⟨hXl, hXc⟩ := P.mem_leviLie.mp hX
  refine P.mem_leviLie.mpr ⟨?_, fun H hH => ?_⟩
  · simpa only [R.coe_adjoint_apply, R.ad_apply] using (R.adjoint z ⟨X, hXl⟩).property
  · have hzH : R.ad z H = H := hz H hH
    rw [← hzH]
    have hu (Y : 𝔸) : R.ad z Y = unitConjugation (R.toUnits z) Y := by
      rw [R.ad_apply, unitConjugation_apply]
    rw [hu, hu]
    change unitConjugation (R.toUnits z) X * unitConjugation (R.toUnits z) H =
      unitConjugation (R.toUnits z) H * unitConjugation (R.toUnits z) X
    rw [← unitConjugation_mul, ← unitConjugation_mul, (hXc H hH).eq]

/-- On the Levi algebra, the zero Levi component acts as the whole Levi element. -/
theorem ad_zeroLeviPart_eq (z : P.leviSubgroup) {X : 𝔸} (hX : X ∈ P.leviLie) :
    R.ad (P.zeroLeviPart z : G) X = R.ad (z : G) X := by
  have hc : Commute (((R.toUnits (P.splitPartExp (P.splitCoord z) : G)) : 𝔸ˣ) : 𝔸) X := by
    rw [P.coe_splitPartExp, R.coe_toUnits_exp]
    exact ((P.mem_leviLie.mp hX).2 _ (P.splitCoord z).2).symm.exp_left
  have ha : R.ad (P.splitPartExp (P.splitCoord z) : G) X = X := by
    rw [R.ad_apply, hc.eq, mul_assoc, Units.mul_inv, mul_one]
  conv_rhs => rw [← P.zeroLeviPart_mul_splitPartExp z]
  rw [R.ad_mul, ha]

/-- Adjoint operators of the maximal compact subgroup are uniformly bounded. -/
theorem exists_norm_ad_inv_compact_le :
    ∃ M > (0 : ℝ), ∀ k : K, ∀ Y : 𝔸, ‖R.ad (k : G)⁻¹ Y‖ ≤ M * ‖Y‖ := by
  let : CompactSpace K := R.compactSpace_maximalCompact
  let f : K → ℝ := fun k =>
    ‖((R.toUnits (k : G)⁻¹ : 𝔸ˣ) : 𝔸)‖ * ‖(((R.toUnits (k : G)⁻¹)⁻¹ : 𝔸ˣ) : 𝔸)‖
  have hf : Continuous f := by
    have hu : Continuous (fun k : K => R.toUnits (k : G)⁻¹) :=
      R.isEmbedding.continuous.comp continuous_subtype_val.inv
    exact (Units.continuous_val.comp hu).norm.mul (Units.continuous_coe_inv.comp hu).norm
  obtain ⟨k₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuousOn
  refine ⟨f k₀ + 1, by positivity, fun k Y => ?_⟩
  have hk : f k ≤ f k₀ := hmax (Set.mem_univ k)
  rw [R.ad_apply]
  calc _ ≤ ‖((R.toUnits (k : G)⁻¹ : 𝔸ˣ) : 𝔸)‖ * ‖Y‖ *
        ‖(((R.toUnits (k : G)⁻¹)⁻¹ : 𝔸ˣ) : 𝔸)‖ :=
        (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ = f k * ‖Y‖ := by ring
    _ ≤ (f k₀ + 1) * ‖Y‖ := by gcongr; linarith

/-- The displacement of an element of the Levi algebra by the opposite radical. -/
def leviDisplacement {X : 𝔸} (hX : X ∈ P.leviLie) (n : N̄) : V :=
  ⟨R.ad (n : G) X - X,
    (Q).ad_sub_mem_nilradical_of_mem_leviLie hX (P.coverNbar_id ▸ n.property)⟩

private def leviCompressionRightHandSide (X : 𝔸) (k : K) : V :=
  -(oppositeTraceEquiv P).symm (oppositeTraceLinear P (R.ad (k : G)⁻¹ X))

private theorem oppositeTrace_leviLie {X : 𝔸} (hX : X ∈ P.leviLie) :
    oppositeTraceLinear P X = 0 := by
  ext Y
  exact P.traceFormPairing_eq_zero_of_mem_leviLie hX Y.property

private theorem oppositeAdCompression_leviDisplacement {X : 𝔸} (hX : X ∈ P.leviLie) (n : N̄)
    (k : K) (s : P.inducingSubgroup) (hks : (k : G) * (s : G) = n) :
    oppositeAdCompression P k (P.leviDisplacement hX n) =
      leviCompressionRightHandSide P X k := by
  have hkn : (k : G)⁻¹ * (n : G) = (s : G) := by rw [← hks, inv_mul_cancel_left]
  change (oppositeTraceEquiv P).symm
    (oppositeTraceLinear P (R.ad (k : G)⁻¹ (R.ad (n : G) X - X))) = _
  rw [map_sub, map_sub, ← R.ad_mul, hkn, oppositeTrace_inducing_ad P, oppositeTrace_leviLie P hX,
    map_zero, zero_sub, map_neg]
  rfl

private def leviScaledDisplacement (X : 𝔸) (k : K) : V :=
  let e := Module.finBasis ℝ V
  e.equivFun.symm ((LinearMap.toMatrix e e (oppositeAdCompression P k)).cramer
    (e.equivFun (leviCompressionRightHandSide P X k)))

private theorem continuous_leviScaledDisplacement (X : 𝔸) :
    Continuous (leviScaledDisplacement P X) := by
  classical
  let e := Module.finBasis ℝ V
  let L := (oppositeTraceEquiv P).symm.toLinearMap ∘ₗ oppositeTraceLinear P
  let A (k : K) := LinearMap.toMatrix e e (oppositeAdCompression P k)
  let b (k : K) := e.equivFun (leviCompressionRightHandSide P X k)
  have hA (i j : _) : Continuous (fun k => A k i j) := by
    simp only [A, LinearMap.toMatrix_apply]
    exact ((e.coord i).comp L).continuous_of_finiteDimensional.comp
      ((continuous_ad_eval (e j : 𝔸)).comp continuous_subtype_val.inv)
  have hb (i : _) : Continuous (fun k => b k i) :=
    (e.coord i).continuous_of_finiteDimensional.comp
      (L.continuous_of_finiteDimensional.comp
        ((continuous_ad_eval X).comp continuous_subtype_val.inv)).neg
  exact e.equivFun.symm.toLinearMap.continuous_of_finiteDimensional.comp
    ((continuous_matrix hA).matrix_cramer (continuous_pi hb))

private theorem leviScaledDisplacement_eq_smul {X : 𝔸} (hX : X ∈ P.leviLie) (n : N̄) (k : K)
    (s : P.inducingSubgroup) (hks : (k : G) * (s : G) = n) :
    leviScaledDisplacement P X k =
      (oppositeAdCompression P k).det • P.leviDisplacement hX n := by
  classical
  let e := Module.finBasis ℝ V
  let T := oppositeAdCompression P k
  let A := LinearMap.toMatrix e e T
  let x := P.leviDisplacement hX n
  have hx : T x = leviCompressionRightHandSide P X k :=
    oppositeAdCompression_leviDisplacement P hX n k s hks
  have he : e.equivFun (T x) = A *ᵥ e.equivFun x :=
    (LinearMap.toMatrix_mulVec_repr e e T x).symm
  change e.equivFun.symm (A.cramer (e.equivFun (leviCompressionRightHandSide P X k))) = T.det • x
  apply e.equivFun.injective
  rw [e.equivFun.apply_symm_apply, ← hx, he, Matrix.cramer_eq_adjugate_mulVec,
    Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    map_smul, LinearMap.det_toMatrix]

/-- The opposite split weight controls the displacement of a Levi element by the
opposite radical. -/
theorem exists_norm_leviDisplacement_le {X : 𝔸} (hX : X ∈ P.leviLie) :
    ∃ C > (0 : ℝ), ∀ n : N̄,
      ‖P.leviDisplacement hX n‖ ≤ C * Real.exp (2 * P.rho (P.inductionSplitCoord (n : G))) := by
  let : CompactSpace K := R.compactSpace_maximalCompact
  obtain ⟨k₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_leviScaledDisplacement P X).norm.continuousOn
  refine ⟨‖leviScaledDisplacement P X k₀‖ + 1, by positivity, fun n => ?_⟩
  let k := P.compactPart (n : G)
  let s := P.inducingPart (n : G)
  have hks : (k : G) * (s : G) = n := P.compactPart_mul_inducingPart (n : G)
  let y := 2 * P.rho (P.inductionSplitCoord (n : G))
  have hdet : |(oppositeAdCompression P k).det| = Real.exp (-y) := by
    apply (sq_eq_sq₀ (abs_nonneg _) (Real.exp_nonneg _)).mp
    rw [sq_abs, oppositeAdCompression_det P n k s hks, pow_two, ← Real.exp_add]
    congr 1
    dsimp only [y]
    ring
  have hk : ‖leviScaledDisplacement P X k‖ ≤ ‖leviScaledDisplacement P X k₀‖ :=
    hmax (Set.mem_univ k)
  rw [leviScaledDisplacement_eq_smul P hX n k s hks, norm_smul, Real.norm_eq_abs, hdet] at hk
  have h := mul_le_mul_of_nonneg_left (hk.trans (le_add_of_nonneg_right zero_le_one))
    (Real.exp_nonneg y)
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_comm] at h

/-- Along the opposite radical, the adjoint action of the zero Levi component of the
Iwasawa decomposition on a Levi element grows at most like the exponential of twice
the half sum of positive roots. -/
theorem exists_norm_ad_zeroLeviPart_le {X : 𝔸} (hX : X ∈ P.leviLie) :
    ∃ C > (0 : ℝ), ∀ n : N̄,
      ‖R.ad (P.zeroLeviPart (P.inducingLevi (P.inducingPart (n : G))) : G) X‖ ≤
        C * (1 + Real.exp (2 * P.rho (P.inductionSplitCoord (n : G)))) := by
  obtain ⟨C₁, hC₁, hD⟩ := P.exists_norm_leviDisplacement_le hX
  obtain ⟨C₂, hC₂, hproj⟩ :=
    Submodule.exists_norm_le_mul_norm_add_of_disjoint P.disjoint_leviLie_nilradical
  obtain ⟨M, hM, hK⟩ := exists_norm_ad_inv_compact_le (R := R)
  refine ⟨C₂ * M * (‖X‖ + C₁), by positivity, fun n => ?_⟩
  let k := P.compactPart (n : G)
  let s := P.inducingPart (n : G)
  have hks : (k : G) * (s : G) = n := P.compactPart_mul_inducingPart (n : G)
  obtain ⟨z, hz, m, hm, hzm⟩ := P.exists_eq_mul_of_mem_inducingSubgroup s.2
  have hlev : (P.inducingLevi s : G) = z := P.inducingLevi_eq hz hm hzm
  rw [P.ad_zeroLeviPart_eq _ hX, hlev]
  set y := Real.exp (2 * P.rho (P.inductionSplitCoord (n : G)))
  have hsplit : R.ad (s : G) X = R.ad z X + R.ad z (R.ad m X - X) := by
    rw [← hzm, R.ad_mul, map_sub]
    abel
  have hL : R.ad z X ∈ P.leviLie := P.ad_mem_leviLie_of_mem_leviSubgroup hz hX
  have hN : R.ad z (R.ad m X - X) ∈ P.nilradical :=
    P.ad_mem_nilradical (P.leviSubgroup_le_inducingSubgroup hz)
      (P.ad_sub_mem_nilradical_of_mem_leviLie hX hm)
  have h1 := hproj _ hL _ hN
  rw [← hsplit] at h1
  have hs : R.ad (s : G) X = R.ad (k : G)⁻¹ (X + (P.leviDisplacement hX n : 𝔸)) := by
    have hsk : (s : G) = (k : G)⁻¹ * n := by rw [← hks, inv_mul_cancel_left]
    rw [hsk, R.ad_mul]
    congr 1
    change R.ad (n : G) X = X + (R.ad (n : G) X - X)
    abel
  have h2 : ‖R.ad (s : G) X‖ ≤ M * (‖X‖ + C₁ * y) := by
    rw [hs]
    refine (hK k _).trans ?_
    gcongr
    exact (norm_add_le _ _).trans (by gcongr; exact hD n)
  have hy : 0 < y := Real.exp_pos _
  have h3 : ‖X‖ + C₁ * y ≤ (‖X‖ + C₁) * (1 + y) := by
    nlinarith [norm_nonneg X]
  calc ‖R.ad z X‖ ≤ C₂ * ‖R.ad (s : G) X‖ := h1
    _ ≤ C₂ * (M * (‖X‖ + C₁ * y)) := by gcongr
    _ ≤ C₂ * (M * ((‖X‖ + C₁) * (1 + y))) := by gcongr
    _ = C₂ * M * (‖X‖ + C₁) * (1 + y) := by ring

end Langlands.RealReductive.ParabolicPair
