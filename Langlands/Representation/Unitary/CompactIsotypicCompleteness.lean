import Langlands.Automorphic.PlaceComponentDetection
import Langlands.Representation.Unitary.CompactUnitaryHilbertBasis
import Langlands.Representation.Archimedean.CompactIsotypicProjection
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.L2Space

/-! # Completeness of isotypic projections on a compact group

A continuous function on a compact group whose isotypic projections all vanish is zero
(`eq_zero_of_forall_integral_isotypicWeight_mul_eq_zero`). The proof uses the right regular
representation `compactRightRegular` on `L²`, its decomposition into finite-dimensional
irreducible subspaces, and the matrix coefficients `coefficientMatrix` of these subspaces.
-/

noncomputable section

open MeasureTheory Filter Matrix
open scoped InnerProductSpace

namespace Langlands.Analysis

section RightRegular

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [ν.IsMulRightInvariant]

/-- Right translation `φ ↦ φ(· k)` on `L²(K, ν)` for a right-invariant measure. -/
def compactRightTranslateL2 (k : K) : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 ν :=
  Lp.compMeasurePreservingₗᵢ ℂ (· * k) (measurePreserving_mul_right ν k)

/-- The right regular representation on `L²(K, ν)`. -/
def compactRightRegular : Representation ℂ K (Lp ℂ 2 ν) where
  toFun k := (compactRightTranslateL2 ν k).toLinearMap
  map_one' := by
    refine LinearMap.ext fun φ => ?_
    change Lp.compMeasurePreserving (· * (1 : K)) (measurePreserving_mul_right ν 1) φ = φ
    refine Lp.ext ((Lp.coeFn_compMeasurePreserving φ _).trans
      (Eventually.of_forall fun q => ?_))
    simp only [Function.comp_apply, mul_one]
  map_mul' g h := by
    refine LinearMap.ext fun φ => ?_
    change Lp.compMeasurePreserving (· * (g * h)) (measurePreserving_mul_right ν (g * h)) φ =
      Lp.compMeasurePreserving (· * g) (measurePreserving_mul_right ν g)
        (Lp.compMeasurePreserving (· * h) (measurePreserving_mul_right ν h) φ)
    refine Lp.ext ((Lp.coeFn_compMeasurePreserving φ _).trans ?_)
    refine EventuallyEq.symm ((Lp.coeFn_compMeasurePreserving _ _).trans ?_)
    refine ((measurePreserving_mul_right ν g).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving φ (measurePreserving_mul_right ν h))).trans
      (Eventually.of_forall fun q => ?_)
    simp only [Function.comp_apply, mul_assoc]

theorem compactRightRegular_apply (k : K) (φ : Lp ℂ 2 ν) :
    compactRightRegular ν k φ =
      Lp.compMeasurePreserving (· * k) (measurePreserving_mul_right ν k) φ := rfl

theorem norm_compactRightRegular_apply (k : K) (φ : Lp ℂ 2 ν) :
    ‖compactRightRegular ν k φ‖ = ‖φ‖ :=
  Lp.norm_compMeasurePreserving φ _

theorem inner_compactRightRegular (k : K) (φ ψ : Lp ℂ 2 ν) :
    ⟪compactRightRegular ν k φ, compactRightRegular ν k ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ :=
  (compactRightTranslateL2 ν k).inner_map_map φ ψ

variable [R1Space K] [ν.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ν]

theorem continuous_compactRightRegular_apply (φ : Lp ℂ 2 ν) :
    Continuous fun k : K => compactRightRegular ν k φ := by
  let r : C(K × K, K) := ⟨fun p => p.2 * p.1, continuous_snd.mul continuous_fst⟩
  exact continuous_const.compMeasurePreservingLp r.curry.continuous
    (fun k => measurePreserving_mul_right ν k) (by simp)

end RightRegular

section Coefficients

variable {K E : Type*} [Group K] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (ρ : Representation ℂ K E) {P : Submodule ℂ E} (hPi : ∀ k, ∀ x ∈ P, ρ k x ∈ P)

theorem coe_restrictRep_apply (k : K) (x : P) : ((Langlands.Automorphic.PlaceComponent.restrictRep ρ P hPi k x : P) : E) = ρ k x := rfl

variable [FiniteDimensional ℂ P]

/-- The matrix coefficients `⟪b a, ρ(k) b c⟫` of the restriction of `ρ` to a
finite-dimensional invariant subspace, in its standard orthonormal basis `b`. -/
def coefficientMatrix :
    K →* Matrix (Fin (Module.finrank ℂ P)) (Fin (Module.finrank ℂ P)) ℂ :=
  (LinearMap.toMatrixOrthonormal (stdOrthonormalBasis ℂ P)).toRingEquiv.toMonoidHom.comp
    (Langlands.Automorphic.PlaceComponent.restrictRep ρ P hPi)

theorem coefficientMatrix_apply (k : K) (a c : Fin (Module.finrank ℂ P)) :
    coefficientMatrix ρ hPi k a c =
      ⟪stdOrthonormalBasis ℂ P a, Langlands.Automorphic.PlaceComponent.restrictRep ρ P hPi k (stdOrthonormalBasis ℂ P c)⟫_ℂ :=
  LinearMap.toMatrixOrthonormal_apply_apply _ _ a c

/-- Expansion of a translate of a basis vector in the basis. -/
theorem restrictRep_apply_eq_sum (k : K) (c : Fin (Module.finrank ℂ P)) :
    Langlands.Automorphic.PlaceComponent.restrictRep ρ P hPi k (stdOrthonormalBasis ℂ P c) =
      ∑ a, coefficientMatrix ρ hPi k a c • stdOrthonormalBasis ℂ P a := by
  simp only [coefficientMatrix_apply]
  exact ((stdOrthonormalBasis ℂ P).sum_repr' _).symm

theorem continuous_coefficientMatrix [TopologicalSpace K]
    (hcont : ∀ x, Continuous fun k => ρ k x) : Continuous (coefficientMatrix ρ hPi) := by
  refine continuous_matrix fun a c => ?_
  simp only [coefficientMatrix_apply, Submodule.coe_inner, coe_restrictRep_apply]
  exact continuous_const.inner (hcont _)

theorem coefficientMatrix_mem_unitaryGroup (hu : ∀ k x y, ⟪ρ k x, ρ k y⟫_ℂ = ⟪x, y⟫_ℂ)
    (k : K) : coefficientMatrix ρ hPi k ∈ unitaryGroup (Fin (Module.finrank ℂ P)) ℂ := by
  rw [mem_unitaryGroup_iff']
  ext a c
  let b := stdOrthonormalBasis ℂ P
  have hstar (e : Fin (Module.finrank ℂ P)) :
      star (coefficientMatrix ρ hPi k e a) = ⟪Langlands.Automorphic.PlaceComponent.restrictRep ρ P hPi k (b a), b e⟫_ℂ := by
    rw [coefficientMatrix_apply]
    exact inner_conj_symm _ _
  simp only [Matrix.mul_apply, Matrix.star_apply, hstar, Matrix.one_apply]
  simp only [coefficientMatrix_apply]
  rw [b.sum_inner_mul_inner, Submodule.coe_inner, coe_restrictRep_apply, coe_restrictRep_apply, hu,
    ← Submodule.coe_inner]
  exact orthonormal_iff_ite.mp b.orthonormal a c

/-- The coefficient vector of `ρ(k) x` is the matrix of `ρ(k)` applied to the coefficient
vector of `x`. -/
theorem equivFun_restrictRep_apply (k : K) (x : P) :
    (stdOrthonormalBasis ℂ P).toBasis.equivFun (Langlands.Automorphic.PlaceComponent.restrictRep ρ P hPi k x) =
      coefficientMatrix ρ hPi k *ᵥ (stdOrthonormalBasis ℂ P).toBasis.equivFun x := by
  have := LinearMap.toMatrix_mulVec_repr (stdOrthonormalBasis ℂ P).toBasis
    (stdOrthonormalBasis ℂ P).toBasis (Langlands.Automorphic.PlaceComponent.restrictRep ρ P hPi k) x
  simp only [Module.Basis.equivFun_apply]
  exact this.symm

/-- The matrix coefficients of an irreducible finite-dimensional invariant subspace form an
irreducible matrix representation. -/
theorem coefficientMatrix_irreducible
    (hirr : ∀ W : Submodule ℂ E, W ≤ P → IsClosed (W : Set E) → (∀ k, ∀ x ∈ W, ρ k x ∈ W) →
      W = ⊥ ∨ W = P)
    (W : Submodule ℂ (Fin (Module.finrank ℂ P) → ℂ))
    (hW : ∀ k, ∀ x ∈ W, coefficientMatrix ρ hPi k *ᵥ x ∈ W) : W = ⊥ ∨ W = ⊤ := by
  let e : P ≃ₗ[ℂ] (Fin (Module.finrank ℂ P) → ℂ) := (stdOrthonormalBasis ℂ P).toBasis.equivFun
  let WE : Submodule ℂ E := (W.comap (e : P →ₗ[ℂ] (Fin (Module.finrank ℂ P) → ℂ))).map P.subtype
  have hWE : WE ≤ P := Submodule.map_subtype_le P _
  have : FiniteDimensional ℂ WE := Submodule.finiteDimensional_of_le hWE
  have hWEi : ∀ k, ∀ x ∈ WE, ρ k x ∈ WE := by
    rintro k _ ⟨x, hx, rfl⟩
    refine ⟨Langlands.Automorphic.PlaceComponent.restrictRep ρ P hPi k x, ?_, rfl⟩
    change e (Langlands.Automorphic.PlaceComponent.restrictRep ρ P hPi k x) ∈ W
    rw [equivFun_restrictRep_apply]
    exact hW k _ hx
  have hmem (w : Fin (Module.finrank ℂ P) → ℂ) (hw : w ∈ W) : ((e.symm w : P) : E) ∈ WE :=
    ⟨e.symm w, by simpa [e] using hw, rfl⟩
  rcases hirr WE hWE WE.closed_of_finiteDimensional hWEi with h0 | hT
  · left
    rw [eq_bot_iff]
    intro w hw
    have h1 := hmem w hw
    rw [h0, Submodule.mem_bot] at h1
    have h2 : e.symm w = 0 := Subtype.ext h1
    rw [Submodule.mem_bot]
    simpa using congrArg e h2
  · right
    rw [eq_top_iff]
    intro w _
    have h1 : ((e.symm w : P) : E) ∈ WE := by
      rw [hT]
      exact (e.symm w).2
    obtain ⟨y, hy, hyw⟩ := h1
    have h2 : y = e.symm w := Subtype.ext hyw
    subst h2
    simpa using hy

end Coefficients

section Compact

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

/-- A left-invariant probability measure on a compact group is right-invariant. -/
theorem isMulRightInvariant_of_isProbabilityMeasure (μ : Measure K) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] : μ.IsMulRightInvariant := by
  have : μ.IsHaarMeasure := { }
  refine ⟨fun g => ?_⟩
  have h := Measure.isMulInvariant_eq_smul_of_compactSpace (Measure.map (· * g) μ) μ
  have h1 := congrArg (fun m : Measure K => m Set.univ) h
  simp only [measure_univ, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one] at h1
  have hc : Measure.haarScalarFactor (Measure.map (· * g) μ) μ = 1 := by
    exact_mod_cast h1.symm
  rw [h, hc, one_smul]

variable (ν : Measure K) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsOpenPosMeasure]

/-- **Completeness of the isotypic projections.** A continuous function `f` on a compact
group such that `∫ d · conj (tr τ(k)) f(x k) dν(k) = 0` for every point `x` and every
continuous irreducible unitary matrix representation `τ` vanishes identically. -/
theorem eq_zero_of_forall_integral_isotypicWeight_mul_eq_zero {f : K → ℂ} (hf : Continuous f)
    (h : ∀ (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ) (hτc : Continuous τ),
      (∀ k, τ k ∈ unitaryGroup (Fin d) ℂ) →
      (∀ W : Submodule ℂ (Fin d → ℂ), (∀ k, ∀ x ∈ W, τ k *ᵥ x ∈ W) → W = ⊥ ∨ W = ⊤) →
      ∀ x, ∫ k, Langlands.Archimedean.isotypicWeight τ hτc k * f (x * k) ∂ν = 0) :
    f = 0 := by
  classical
  have : ν.IsMulRightInvariant := isMulRightInvariant_of_isProbabilityMeasure ν
  let ρ := compactRightRegular ν
  let f₀ : C(K, ℂ) := ⟨f, hf⟩
  let Ψ : C(K, C(K, ℂ)) := ContinuousMap.curry
    ⟨fun p : K × K => f (p.2 * p.1), hf.comp (continuous_snd.mul continuous_fst)⟩
  let T : C(K, ℂ) →L[ℂ] Lp ℂ 2 ν := ContinuousMap.toLp 2 ν ℂ
  let F : Lp ℂ 2 ν := T f₀
  have hρF (k : K) : ρ k F = T (Ψ k) := by
    refine Lp.ext ?_
    refine (Lp.coeFn_compMeasurePreserving F _).trans ?_
    refine ((measurePreserving_mul_right ν k).quasiMeasurePreserving.ae_eq_comp
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν f₀)).trans ?_
    refine EventuallyEq.trans (Eventually.of_forall fun y => ?_)
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν (Ψ k)).symm
    rfl
  obtain ⟨A, hA, -, hdense⟩ := exists_orthogonal_irreducible_family_of_compact ρ
    (norm_compactRightRegular_apply ν) (continuous_compactRightRegular_apply ν)
  have hperp : ∀ P ∈ A, P ≤ (ℂ ∙ F)ᗮ := by
    intro P hP
    obtain ⟨hPirr, hPfin⟩ := hA P hP
    have hPi : ∀ k, ∀ x ∈ P, ρ k x ∈ P := hPirr.2.2.1
    let n := Module.finrank ℂ P
    let b := stdOrthonormalBasis ℂ P
    let τ := coefficientMatrix ρ hPi
    have hτc : Continuous τ :=
      continuous_coefficientMatrix ρ hPi (continuous_compactRightRegular_apply ν)
    have hτu : ∀ k, τ k ∈ unitaryGroup (Fin n) ℂ :=
      coefficientMatrix_mem_unitaryGroup ρ hPi (inner_compactRightRegular ν)
    have hτi := coefficientMatrix_irreducible ρ hPi hPirr.2.2.2
    let ι := Langlands.Archimedean.isotypicWeight τ hτc
    have hb : ∀ c, ⟪(b c : Lp ℂ 2 ν), F⟫_ℂ = 0 := by
      intro c
      -- the coefficient `⟪b c, ρ(k) F⟫` in terms of the matrix coefficients
      have h1 (k : K) : ⟪(b c : Lp ℂ 2 ν), ρ k F⟫_ℂ = ∑ a, τ k c a * ⟪(b a : Lp ℂ 2 ν), F⟫_ℂ := by
        have hinv : ⟪(b c : Lp ℂ 2 ν), ρ k F⟫_ℂ = ⟪ρ k⁻¹ (b c : Lp ℂ 2 ν), F⟫_ℂ := by
          rw [← inner_compactRightRegular ν k⁻¹ (b c : Lp ℂ 2 ν) (ρ k F)]
          congr 1
          exact Representation.inv_self_apply ρ k F
        have hexp : ρ k⁻¹ (b c : Lp ℂ 2 ν) = ∑ a, τ k⁻¹ a c • (b a : Lp ℂ 2 ν) := by
          rw [← coe_restrictRep_apply ρ hPi, restrictRep_apply_eq_sum ρ hPi]
          simp only [Submodule.coe_sum, Submodule.coe_smul]
          rfl
        rw [hinv, hexp, sum_inner]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [inner_smul_left, Langlands.Archimedean.map_inv_eq_star τ hτu, Matrix.star_apply]
        simp
      have h2 : ∫ k, ι k * ⟪(b c : Lp ℂ 2 ν), ρ k F⟫_ℂ ∂ν = ⟪(b c : Lp ℂ 2 ν), F⟫_ℂ := by
        have hent (a : Fin n) : Integrable (fun k => ι k * τ k c a * ⟪(b a : Lp ℂ 2 ν), F⟫_ℂ) ν :=
          ((ι.continuous.mul (hτc.matrix_elem c a)).mul continuous_const).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        simp only [h1, Finset.mul_sum, ← mul_assoc]
        rw [integral_finsetSum _ fun a _ => hent a]
        simp only [integral_mul_const]
        simp only [ι, Langlands.Archimedean.integral_isotypicWeight_mul_apply τ ν hτc hτu hτi,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      have h3 : ∫ k, ι k * ⟪(b c : Lp ℂ 2 ν), ρ k F⟫_ℂ ∂ν = 0 := by
        have hcont : Continuous fun k => ι k • Ψ k := ι.continuous.smul Ψ.continuous
        have hint : Integrable (fun k => ι k • Ψ k) ν :=
          hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hzero : ∫ k, ι k • Ψ k ∂ν = 0 := by
          ext y
          rw [ContinuousMap.zero_apply, ← ContinuousMap.evalCLM_apply (R := ℂ),
            ← (ContinuousMap.evalCLM (R := ℂ) y).integral_comp_comm hint]
          simp only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul]
          exact h n τ hτc hτu hτi y
        calc
          ∫ k, ι k * ⟪(b c : Lp ℂ 2 ν), ρ k F⟫_ℂ ∂ν = ∫ k, ⟪(b c : Lp ℂ 2 ν), T (ι k • Ψ k)⟫_ℂ ∂ν := by
            congr 1
            funext k
            rw [hρF, map_smul, inner_smul_right]
          _ = ⟪(b c : Lp ℂ 2 ν), ∫ k, T (ι k • Ψ k) ∂ν⟫_ℂ := integral_inner (T.integrable_comp hint) _
          _ = 0 := by rw [T.integral_comp_comm hint, hzero, map_zero, inner_zero_right]
      rw [← h2, h3]
    intro v hv
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    have hv' : v = ∑ a, ⟪b a, (⟨v, hv⟩ : P)⟫_ℂ • (b a : Lp ℂ 2 ν) := by
      have := congrArg Subtype.val (b.sum_repr' ⟨v, hv⟩)
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using this.symm
    rw [hv', inner_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [inner_smul_right, inner_eq_zero_symm.mp (hb a), mul_zero]
  have hle : (⊤ : Submodule ℂ (Lp ℂ 2 ν)) ≤ (ℂ ∙ F)ᗮ := by
    rw [← hdense]
    exact Submodule.topologicalClosure_minimal _ (sSup_le hperp) (Submodule.isClosed_orthogonal _)
  have hF : F = 0 := by
    have := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle (Submodule.mem_top (x := F)))
    exact inner_self_eq_zero.mp this
  have : f₀ = 0 := by
    apply (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) (E := ℂ) ν)
    rw [map_zero]
    exact hF
  exact congrArg (fun g : C(K, ℂ) => (g : K → ℂ)) this

end Compact

end Langlands.Analysis
