import Langlands.Shimura.Unitary.SimilitudeScalarSplitCentre
import Langlands.Shimura.Unitary.SimilitudeArchimedeanMaximalCompact
import Langlands.Shimura.Unitary.SimilitudeAdelicEnveloping
import Langlands.Shimura.Unitary.SimilitudePlotSmooth
import Langlands.Shimura.Unitary.SimilitudeAutomorphicForms

/-! # Automorphic functions on the group scheme are automorphic forms on `GG`

Let `D` be a division datum with Harris signature charts `C` under Harris's rank alternative.
Transport along `GG(𝔸) ≅ GG(ℝ) × GG(𝔸_f)` (`D.adelicFunctionEquiv`) carries every function `φ`
on the adelic points of the similitude group scheme that is left invariant under `A_G G(ℚ)`,
smooth, finite under the compact part of `K_∞` and `𝔷`-finite to an automorphic form on `GG`
in the sense of `D.automorphicForms C` (`adelicFunctionEquiv_mem_automorphicForms`).

Finiteness under the full Kottwitz `K_∞` comes from finiteness under its compact part: every
element of `K_∞` is a product `k₀ t` of an element `k₀` of multiplier one and a positive real
scalar `t` (`exists_archimedeanCompact_mul_realScalar`), and `φ` is right invariant under the
positive real scalars because they lie in `A_G`.

See `SimilitudeGroupSchemeAutomorphic.md`.
-/

noncomputable section

open scoped Classical TensorProduct CategoryTheory.MonObj Topology
open NumberField CategoryTheory AlgebraicGeometry

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution Langlands.Global Langlands.GroupScheme RestrictionSplitCentre
open Langlands.Automorphic.GroupSchemeFunctions Langlands.FiniteVectors

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {d : ℕ}

/-! ### Transport of functions -/

/-- **Transport of functions** along `GG(𝔸) ≅ GG(ℝ) × GG(𝔸_f)`: a function `φ` on the adelic
points of the similitude group scheme goes to `φ ∘ D.adelicPointsContinuousEquiv.symm`. -/
def adelicFunctionEquiv :
    (AdelicGroupPoints ℚ D.rationalGroupScheme → ℂ) ≃ₗ[ℂ] (D.AdelicPoints → ℂ) :=
  LinearEquiv.funCongrLeft ℂ ℂ D.adelicPointsContinuousEquiv.symm.toMulEquiv.toEquiv

omit [IsScalarTower E K A] in
@[simp] theorem adelicFunctionEquiv_apply (φ : AdelicGroupPoints ℚ D.rationalGroupScheme → ℂ)
    (p : D.AdelicPoints) :
    D.adelicFunctionEquiv φ p = φ (D.adelicPointsContinuousEquiv.symm p) :=
  rfl

omit [IsScalarTower E K A] in
theorem adelicFunctionEquiv_comp (φ : AdelicGroupPoints ℚ D.rationalGroupScheme → ℂ) :
    D.adelicFunctionEquiv φ ∘ D.adelicPointsContinuousEquiv = φ := by
  funext g
  simp only [Function.comp_apply, adelicFunctionEquiv_apply,
    ContinuousMulEquiv.symm_apply_apply]

omit [IsScalarTower E K A] in
theorem adelicPointsContinuousEquiv_symm_mk (x : D.rationalInvolution.Points ℝ)
    (y : D.rationalInvolution.FiniteAdelicPoints) :
    D.adelicPointsContinuousEquiv.symm (x, y) =
      AdelicGroupPoints.pair ℚ _ (D.infiniteAdelicPointsContinuousEquiv.symm x)
        (D.finiteAdelicPointsContinuousEquiv.symm y) := by
  apply D.adelicPointsContinuousEquiv.injective
  rw [ContinuousMulEquiv.apply_symm_apply, adelicPointsContinuousEquiv_pair,
    ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply]

omit [IsScalarTower E K A] in
theorem adelicPointsContinuousEquiv_symm_mul_ofInfinite (p : D.AdelicPoints)
    (x : InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme) :
    D.adelicPointsContinuousEquiv.symm p * AdelicGroupPoints.ofInfinite ℚ _ x =
      D.adelicPointsContinuousEquiv.symm (p.1 * D.infiniteAdelicPointsContinuousEquiv x, p.2) := by
  apply D.adelicPointsContinuousEquiv.injective
  rw [_root_.map_mul, ContinuousMulEquiv.apply_symm_apply, adelicPointsContinuousEquiv_ofInfinite,
    ContinuousMulEquiv.apply_symm_apply]
  exact Prod.ext rfl (mul_one p.2)

omit [IsScalarTower E K A] in
theorem adelicPointsContinuousEquiv_symm_mul_ofFinite (p : D.AdelicPoints)
    (l : FiniteAdelicGroupPoints ℚ D.rationalGroupScheme) :
    D.adelicPointsContinuousEquiv.symm p * AdelicGroupPoints.ofFinite ℚ _ l =
      D.adelicPointsContinuousEquiv.symm (p.1, p.2 * D.finiteAdelicPointsContinuousEquiv l) := by
  apply D.adelicPointsContinuousEquiv.injective
  rw [_root_.map_mul, ContinuousMulEquiv.apply_symm_apply, adelicPointsContinuousEquiv_ofFinite,
    ContinuousMulEquiv.apply_symm_apply]
  exact Prod.ext (mul_one p.1) rfl

omit [IsScalarTower E K A] in
/-- The archimedean slices of a transported function are the infinite slices of the original
function. -/
theorem adelicFunctionEquiv_slice (φ : AdelicGroupPoints ℚ D.rationalGroupScheme → ℂ)
    (y : D.rationalInvolution.FiniteAdelicPoints) :
    (fun a => D.adelicFunctionEquiv φ (D.infiniteAdelicPointsContinuousEquiv a, y)) =
      functionInfiniteSlice ℚ D.rationalGroupScheme φ
        (D.finiteAdelicPointsContinuousEquiv.symm y) := by
  funext a
  rw [adelicFunctionEquiv_apply, adelicPointsContinuousEquiv_symm_mk,
    ContinuousMulEquiv.symm_apply_apply]
  rfl

omit [IsScalarTower E K A] in
/-- **Smoothness.** A function whose infinite slices are plot-smooth transports to a smooth
function on `GG(ℝ) × GG(𝔸_f)`. -/
theorem adelicFunctionEquiv_mem_smoothFunctions
    {φ : AdelicGroupPoints ℚ D.rationalGroupScheme → ℂ}
    (hφ : ∀ b : FiniteAdelicGroupPoints ℚ D.rationalGroupScheme,
      functionInfiniteSlice ℚ D.rationalGroupScheme φ b ∈
        InfinitePlotSmoothFunctions ℚ D.rationalGroupScheme) :
    D.adelicFunctionEquiv φ ∈ D.smoothFunctions := by
  intro y
  apply D.isSmoothReal_of_isPlotSmooth
  have h := hφ (D.finiteAdelicPointsContinuousEquiv.symm y)
  rw [← D.adelicFunctionEquiv_slice φ y] at h
  exact h

/-! ### Kottwitz's `K_∞` is the compact part times the positive scalars -/

omit [IsScalarTower ℚ K A] in
/-- Real scalars lie in Kottwitz's `K_∞`. -/
theorem realScalar_mem_archimedeanCentralizer (t : ℝ) (ht : t ≠ 0) :
    D.realScalar t ht ∈ D.archimedeanCentralizer C := by
  rw [archimedeanCentralizer_eq_centralizer, Subgroup.mem_centralizer_iff]
  intro h _
  exact ((D.rationalInvolution.baseChange ℝ).scalarSimilitude_commute (Units.mk0 t ht) h).eq.symm

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
theorem realScalar_inv_mul_realScalar (t : ℝ) (ht : t ≠ 0) :
    D.realScalar t⁻¹ (inv_ne_zero ht) * D.realScalar t ht = 1 := by
  change (D.rationalInvolution.baseChange ℝ).scalarSimilitude _ *
    (D.rationalInvolution.baseChange ℝ).scalarSimilitude _ = 1
  rw [← _root_.map_mul, ← _root_.map_one (D.rationalInvolution.baseChange ℝ).scalarSimilitude]
  congr 1
  exact Units.ext (inv_mul_cancel₀ ht)

omit [IsScalarTower ℚ K A] in
/-- **Decomposition of `K_∞`.** Under Harris's rank alternative every element of Kottwitz's
`K_∞` is the product of an element of its compact part (multiplier one) and a positive real
scalar. -/
theorem exists_archimedeanCompact_mul_realScalar (hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished)
    {k : D.rationalInvolution.Points ℝ} (hk : k ∈ D.archimedeanCentralizer C) :
    ∃ k₀ ∈ D.archimedeanCompact C, ∃ (t : ℝ) (ht : 0 < t), k = k₀ * D.realScalar t ht.ne' := by
  obtain ⟨m, hmk⟩ : ∃ m : ℝ, ((D.rationalInvolution.baseChange ℝ).multiplier k : ℝ) = m :=
    ⟨_, rfl⟩
  have hm : 0 < m := hmk ▸ D.realMultiplier_positive C hr k
  have ht : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have htt : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm.le
  refine ⟨k * D.realScalar (Real.sqrt m)⁻¹ (inv_ne_zero ht.ne'),
    ⟨mul_mem hk (D.realScalar_mem_archimedeanCentralizer C _ _), ?_⟩, Real.sqrt m, ht, ?_⟩
  · change Points.multiplier D.rationalInvolution ℝ
        (k * D.realScalar (Real.sqrt m)⁻¹ (inv_ne_zero ht.ne')) = 1
    apply Units.ext
    have h1 : ((Points.multiplier D.rationalInvolution ℝ
        (D.realScalar (Real.sqrt m)⁻¹ (inv_ne_zero ht.ne')) : ℝˣ) : ℝ) =
        (Real.sqrt m)⁻¹ ^ 2 := rfl
    have h2 : ((Points.multiplier D.rationalInvolution ℝ k : ℝˣ) : ℝ) = m := hmk
    rw [_root_.map_mul, Units.val_mul, h1, h2, Units.val_one, inv_pow, Real.sq_sqrt hm.le]
    exact mul_inv_cancel₀ hm.ne'
  · rw [mul_assoc, D.realScalar_inv_mul_realScalar, mul_one]

/-! ### Finiteness under `K_∞` -/

omit [IsScalarTower E K A] in
/-- Left invariance under `A_G G(ℚ)` makes a transported function right invariant under the
positive real scalars, so its right `K_∞`-translates are its translates by the compact
part. -/
theorem realTranslation_eq_of_archimedeanCentralizer (hD : D.IsDivision)
    {φ : AdelicGroupPoints ℚ D.rationalGroupScheme → ℂ}
    (hA : IsLeftInvariantUnder ℚ D.rationalGroupScheme
      (canonicalRationalSubgroup ℚ D.rationalGroupScheme) φ)
    (hs : D.adelicFunctionEquiv φ ∈ D.smoothFunctions) (k₀ : D.rationalInvolution.Points ℝ)
    (t : ℝ) (ht : 0 < t) :
    D.realTranslation (k₀ * D.realScalar t ht.ne') ⟨D.adelicFunctionEquiv φ, hs⟩ =
      D.realTranslation k₀ ⟨D.adelicFunctionEquiv φ, hs⟩ := by
  apply Subtype.ext
  funext p
  rw [realTranslation_apply_coe, realTranslation_apply_coe, ← mul_assoc]
  have hf : IsLeftInvariantUnder ℚ D.rationalGroupScheme
      (canonicalRationalSubgroup ℚ D.rationalGroupScheme)
      (D.adelicFunctionEquiv φ ∘ D.adelicPointsContinuousEquiv) := by
    rw [adelicFunctionEquiv_comp]
    exact hA
  exact D.apply_mul_realScalar_eq_of_isLeftInvariantUnder hD hf t ht (p.1 * k₀, p.2)

/-- **`K_∞`-finiteness.** A function left invariant under `A_G G(ℚ)` and finite under the
compact part of `K_∞` transports to a right `K_∞`-finite function. -/
theorem isFiniteVector_archimedeanTranslation (hD : D.IsDivision)
    (hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished) {φ : AdelicGroupPoints ℚ D.rationalGroupScheme → ℂ}
    (hA : IsLeftInvariantUnder ℚ D.rationalGroupScheme
      (canonicalRationalSubgroup ℚ D.rationalGroupScheme) φ)
    (hK : IsInfiniteSubgroupFiniteFunction ℚ D.rationalGroupScheme
      (D.infiniteArchimedeanCompact C) φ)
    (hs : D.adelicFunctionEquiv φ ∈ D.smoothFunctions) :
    IsFiniteVector (D.archimedeanTranslation C) (⟨D.adelicFunctionEquiv φ, hs⟩ : D.smoothFunctions) := by
  let ψ : D.smoothFunctions := ⟨D.adelicFunctionEquiv φ, hs⟩
  let S := Submodule.span ℂ (Set.range fun k : D.infiniteArchimedeanCompact C =>
    fun g : AdelicGroupPoints ℚ D.rationalGroupScheme =>
      φ (g * AdelicGroupPoints.ofInfinite ℚ _ k))
  have : FiniteDimensional ℂ S := hK
  have hle : (orbitSpan (D.archimedeanTranslation C) ψ).map D.smoothFunctions.subtype ≤
      S.map (D.adelicFunctionEquiv : _ →ₗ[ℂ] _) := by
    rw [orbitSpan, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    obtain ⟨k₀, hk₀, t, ht, hk⟩ := D.exists_archimedeanCompact_mul_realScalar C hr k.2
    have hmem : D.infiniteAdelicPointsContinuousEquiv.symm k₀ ∈ D.infiniteArchimedeanCompact C := by
      change D.infiniteAdelicPointsContinuousEquiv
        (D.infiniteAdelicPointsContinuousEquiv.symm k₀) ∈ D.archimedeanCompact C
      rw [ContinuousMulEquiv.apply_symm_apply]
      exact hk₀
    refine ⟨_, Submodule.subset_span ⟨⟨_, hmem⟩, rfl⟩, ?_⟩
    · have hk' : D.archimedeanTranslation C k ψ = D.realTranslation k₀ ψ := by
        change D.realTranslation (k : D.rationalInvolution.Points ℝ) ψ = _
        rw [hk]
        exact D.realTranslation_eq_of_archimedeanCentralizer hD hA hs k₀ t ht
      show D.adelicFunctionEquiv (fun g => φ (g * AdelicGroupPoints.ofInfinite ℚ _
          (D.infiniteAdelicPointsContinuousEquiv.symm k₀))) =
        ((D.archimedeanTranslation C k ψ : D.smoothFunctions) : D.AdelicPoints → ℂ)
      rw [hk']
      funext p
      rw [realTranslation_apply_coe]
      change φ (D.adelicPointsContinuousEquiv.symm p *
          AdelicGroupPoints.ofInfinite ℚ _ (D.infiniteAdelicPointsContinuousEquiv.symm k₀)) =
        φ (D.adelicPointsContinuousEquiv.symm (p.1 * k₀, p.2))
      rw [adelicPointsContinuousEquiv_symm_mul_ofInfinite, ContinuousMulEquiv.apply_symm_apply]
  have h2 : FiniteDimensional ℂ
      ((orbitSpan (D.archimedeanTranslation C) ψ).map D.smoothFunctions.subtype) :=
    Submodule.finiteDimensional_of_le hle
  exact Module.Finite.equiv
    (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).symm

/-! ### The comparison theorem -/

/-- **Group-scheme automorphic functions are automorphic forms on `GG`.** For a division datum
under Harris's rank alternative, a function on the adelic points of the similitude group scheme
that is left invariant under `A_G G(ℚ)`, smooth, finite under the compact part of `K_∞` and
`𝔷`-finite transports to an automorphic form on `GG(ℝ) × GG(𝔸_f)`. -/
theorem adelicFunctionEquiv_mem_automorphicForms (hD : D.IsDivision)
    (hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished)
    (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
    (hcalc : AdelicDifferentialCommutator ℚ D.rationalGroupScheme hsmooth)
    {φ : AdelicGroupPoints ℚ D.rationalGroupScheme → ℂ}
    (hA : IsLeftInvariantUnder ℚ D.rationalGroupScheme
      (canonicalRationalSubgroup ℚ D.rationalGroupScheme) φ)
    (hsm : IsAdelicSmoothFunction ℚ D.rationalGroupScheme φ)
    (hK : IsInfiniteSubgroupFiniteFunction ℚ D.rationalGroupScheme
      (D.infiniteArchimedeanCompact C) φ)
    (hZ : IsCenterFiniteFunction ℚ D.rationalGroupScheme hsmooth hcalc φ) :
    D.adelicFunctionEquiv φ ∈ D.automorphicForms C := by
  have hs := D.adelicFunctionEquiv_mem_smoothFunctions hsm.2.1
  rw [mem_automorphicForms_iff]
  refine ⟨hs, ?_, ?_, D.isFiniteVector_archimedeanTranslation C hD hr hA hK hs, ?_⟩
  · -- (a) left invariance under `GG(ℚ)`
    intro c q
    rw [adelicFunctionEquiv_apply, adelicFunctionEquiv_apply, _root_.map_mul]
    have hc : D.adelicPointsContinuousEquiv.symm (D.rationalDiagonal c) ∈
        canonicalRationalSubgroup ℚ D.rationalGroupScheme := by
      refine Subgroup.mem_sup_right ⟨D.rationalPointsEquiv.symm c, ?_⟩
      apply D.adelicPointsContinuousEquiv.injective
      rw [ContinuousMulEquiv.apply_symm_apply, adelicPointsContinuousEquiv_rational,
        MulEquiv.apply_symm_apply]
    exact hA _ hc _
  · -- (b) right invariance under a compact open subgroup of `GG(𝔸_f)`
    obtain ⟨L, hLo, hL⟩ := hsm.2.2
    let U : Set D.rationalInvolution.FiniteAdelicPoints :=
      D.finiteAdelicPointsContinuousEquiv.symm ⁻¹' (L : Set (FiniteAdelicGroupPoints ℚ _))
    have hU : U ∈ 𝓝 1 := by
      refine (hLo.preimage D.finiteAdelicPointsContinuousEquiv.symm.continuous).mem_nhds ?_
      change D.finiteAdelicPointsContinuousEquiv.symm 1 ∈ L
      rw [_root_.map_one]
      exact L.one_mem
    have := D.finite_rat
    obtain ⟨H, hH, hHU⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig
      D.rationalInvolution.FiniteAdelicPoints).mp
        D.rationalInvolution.isLocallyProfinite_finiteAdelicPoints).2 U hU
    refine ⟨⟨H, hH⟩, fun u hu q => ?_⟩
    have hl : D.finiteAdelicPointsContinuousEquiv.symm u ∈ L := hHU hu
    rw [adelicFunctionEquiv_apply, adelicFunctionEquiv_apply]
    have h := D.adelicPointsContinuousEquiv_symm_mul_ofFinite q
      (D.finiteAdelicPointsContinuousEquiv.symm u)
    rw [ContinuousMulEquiv.apply_symm_apply] at h
    rw [← h, hL _ hl]
  · -- (d) `Z(𝔤_ℂ)`-finiteness
    rw [D.isCenterFinite_iff_adelicSlice C hsmooth hcalc]
    obtain ⟨J, hJ, hz⟩ := hZ
    refine ⟨J, hJ, fun z hzJ y => ?_⟩
    have hslice : D.adelicSlice hsmooth y ⟨D.adelicFunctionEquiv φ, hs⟩ =
        ⟨functionInfiniteSlice ℚ D.rationalGroupScheme φ
          (D.finiteAdelicPointsContinuousEquiv.symm y), hsm.2.1 _⟩ :=
      Subtype.ext (D.adelicFunctionEquiv_slice φ y)
    rw [hslice]
    exact hz z hzJ _ _

/-- The comparison theorem for automorphic functions on `G(ℚ) \ G(𝔸)` in the group-scheme sense
that are moreover left invariant under `A_G`. -/
theorem adelicFunctionEquiv_mem_automorphicForms_of_isAutomorphicFunctionOn
    (hD : D.IsDivision) (hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished)
    (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
    (hcalc : AdelicDifferentialCommutator ℚ D.rationalGroupScheme hsmooth) {N : ℕ}
    (rho : MatrixRepresentation D.rationalGroupScheme (Fin N))
    {φ : AdelicGroupPoints ℚ D.rationalGroupScheme → ℂ}
    (hφ : IsAutomorphicFunctionOn ℚ D.rationalGroupScheme hsmooth hcalc
      (AdelicGroupPoints.rationalSubgroup ℚ D.rationalGroupScheme)
      (D.infiniteArchimedeanCompact C) rho φ)
    (hA : IsLeftInvariantUnder ℚ D.rationalGroupScheme
      (canonicalRationalSubgroup ℚ D.rationalGroupScheme) φ) :
    D.adelicFunctionEquiv φ ∈ D.automorphicForms C :=
  D.adelicFunctionEquiv_mem_automorphicForms C hD hr hsmooth hcalc hA hφ.2.1 hφ.2.2.1 hφ.2.2.2.1

end Langlands.Shimura.CentralSimpleUnitaryData
