import Langlands.Shimura.Unitary.SimilitudeGroupSchemeAutomorphic
import Langlands.Shimura.PEL.HarrisRealMaximalCompact

/-! # Group-scheme automorphic functions on `GG` for a maximal compact containing `K_c`

The comparison theorem `adelicFunctionEquiv_mem_automorphicForms` of
`Langlands.Shimura.Unitary.SimilitudeGroupSchemeAutomorphic` assumes Harris's rank alternative,
which makes the compact part `K_c = D.archimedeanCompact C` of Kottwitz's `K_∞` a maximal compact
subgroup of `GG(ℝ)`. This module removes that assumption.

* The real maximal compact subgroup `KottwitzReal.harrisRealMaximalCompact D C` contains `K_c`;
  on the infinite adelic points it is `infiniteRealMaximalCompact`, and some maximal compact
  subgroup of `GG(𝔸)` has it as archimedean factor
  (`exists_maximalCompact_infiniteRealMaximalCompact`).
* Every element of `K_∞` is an element of `K_c` times a positive real scalar
  (`exists_archimedeanCompact_mul_positiveRealScalar`), because elements of `K_∞` have positive
  multiplier (`KottwitzReal.multiplier_pos_of_mem_archimedeanCentralizer`).
* A function on `GG(𝔸)` that is left invariant under `A_G GG(ℚ)`, smooth, finite under any
  subgroup `Kinf ⊇ K_c` of the infinite adelic points, and `𝔷`-finite transports to an
  automorphic form on `GG(ℝ) × GG(𝔸_f)` (`adelicFunctionEquiv_mem_automorphicForms_of_le`).

See `SimilitudeGroupSchemeAutomorphicMaximalCompact.md`.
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

/-! ### A maximal compact subgroup containing the compact part of `K_∞` -/

/-- The maximal compact subgroup `KottwitzReal.harrisRealMaximalCompact D C` of `GG(ℝ)`, read on
the infinite adelic points `GG(𝔸_{ℚ,∞}) ≅ GG(ℝ)`. -/
def infiniteRealMaximalCompact : Subgroup (InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme) :=
  (KottwitzReal.harrisRealMaximalCompact D C).comap
    D.infiniteAdelicPointsContinuousEquiv.toMonoidHom

theorem infiniteRealMaximalCompact_isMaximalCompact :
    Langlands.CompactIwasawa.IsMaximalCompact (D.infiniteRealMaximalCompact C) :=
  (Langlands.CompactIwasawa.isMaximalCompact_comap_equiv
    D.infiniteAdelicPointsContinuousEquiv).mpr
      (KottwitzReal.harrisRealMaximalCompact_isMaximalCompact D C)

omit [IsScalarTower ℚ K A] in
theorem archimedeanCompact_le_harrisRealMaximalCompact :
    D.archimedeanCompact C ≤ KottwitzReal.harrisRealMaximalCompact D C :=
  KottwitzReal.archimedeanCentralizer_inf_ker_le_harrisRealMaximalCompact D C

theorem infiniteArchimedeanCompact_le_infiniteRealMaximalCompact :
    D.infiniteArchimedeanCompact C ≤ D.infiniteRealMaximalCompact C :=
  Subgroup.comap_mono (D.archimedeanCompact_le_harrisRealMaximalCompact C)

/-- **A maximal compact subgroup of `GG(𝔸)` with archimedean factor containing `K_c`.** Some
maximal compact subgroup of the adelic points of the similitude group scheme has archimedean
factor `infiniteRealMaximalCompact`. No rank condition is needed. -/
theorem exists_maximalCompact_infiniteRealMaximalCompact :
    ∃ Kmax : Subgroup (AdelicGroupPoints ℚ D.rationalGroupScheme),
      AdelicGroupPoints.IsMaximalCompactSubgroup ℚ D.rationalGroupScheme Kmax ∧
        Kmax.comap (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom =
          D.infiniteRealMaximalCompact C := by
  have hG := D.rationalGroupScheme_isConnectedReductive C
  obtain ⟨K₀, hK₀⟩ := AdelicGroupPoints.parabolicIwasawaStatement ℚ D.rationalGroupScheme hG
    D.rationalGroupScheme (𝟙 _) hG.isParabolicSubgroup_id
  refine ⟨AdelicGroupPoints.factorSubgroup ℚ D.rationalGroupScheme
    (D.infiniteRealMaximalCompact C)
    (K₀.comap (AdelicGroupPoints.ofFinite ℚ D.rationalGroupScheme).toMonoidHom), ?_, ?_⟩
  · exact AdelicGroupPoints.isMaximalCompactSubgroup_factorSubgroup_iff.mpr
      ⟨D.infiniteRealMaximalCompact_isMaximalCompact C, hK₀.isMaximalCompact_comap_ofFinite⟩
  · exact AdelicGroupPoints.comap_ofInfinite_factorSubgroup _ _

/-! ### Automorphic functions without the rank alternative -/

omit [IsScalarTower ℚ K A] in
/-- **Decomposition of `K_∞`.** Every element of Kottwitz's `K_∞` is the product of an element of
its compact part (multiplier one) and a positive real scalar. -/
theorem exists_archimedeanCompact_mul_positiveRealScalar
    {k : D.rationalInvolution.Points ℝ} (hk : k ∈ D.archimedeanCentralizer C) :
    ∃ k₀ ∈ D.archimedeanCompact C, ∃ (t : ℝ) (ht : 0 < t), k = k₀ * D.realScalar t ht.ne' := by
  obtain ⟨m, hmk⟩ : ∃ m : ℝ, ((D.rationalInvolution.baseChange ℝ).multiplier k : ℝ) = m :=
    ⟨_, rfl⟩
  have hm : 0 < m := hmk ▸ KottwitzReal.multiplier_pos_of_mem_archimedeanCentralizer D C k hk
  have ht : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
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

omit [IsScalarTower E K A] in
/-- Finiteness under a subgroup passes to smaller subgroups. -/
theorem IsInfiniteSubgroupFiniteFunction.mono
    {Kinf Kinf' : Subgroup (InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme)}
    (hle : Kinf' ≤ Kinf) {φ : AdelicGroupPoints ℚ D.rationalGroupScheme → ℂ}
    (hK : IsInfiniteSubgroupFiniteFunction ℚ D.rationalGroupScheme Kinf φ) :
    IsInfiniteSubgroupFiniteFunction ℚ D.rationalGroupScheme Kinf' φ := by
  unfold IsInfiniteSubgroupFiniteFunction at hK ⊢
  have hsub : (Set.range fun k : Kinf' => fun g : AdelicGroupPoints ℚ D.rationalGroupScheme =>
        φ (g * AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme k)) ⊆
      Set.range fun k : Kinf => fun g : AdelicGroupPoints ℚ D.rationalGroupScheme =>
        φ (g * AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme k) := by
    rintro _ ⟨k, rfl⟩
    exact ⟨⟨k.1, hle k.2⟩, rfl⟩
  exact Submodule.finiteDimensional_of_le (Submodule.span_mono (R := ℂ) hsub)

/-- **`K_∞`-finiteness.** A function left invariant under `A_G G(ℚ)` and finite under a subgroup
of the infinite adelic points containing the compact part of `K_∞` transports to a right
`K_∞`-finite function. -/
theorem isFiniteVector_archimedeanTranslation_of_le (hD : D.IsDivision)
    {Kinf : Subgroup (InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme)}
    (hle : D.infiniteArchimedeanCompact C ≤ Kinf)
    {φ : AdelicGroupPoints ℚ D.rationalGroupScheme → ℂ}
    (hA : IsLeftInvariantUnder ℚ D.rationalGroupScheme
      (canonicalRationalSubgroup ℚ D.rationalGroupScheme) φ)
    (hK : IsInfiniteSubgroupFiniteFunction ℚ D.rationalGroupScheme Kinf φ)
    (hs : D.adelicFunctionEquiv φ ∈ D.smoothFunctions) :
    IsFiniteVector (D.archimedeanTranslation C)
      (⟨D.adelicFunctionEquiv φ, hs⟩ : D.smoothFunctions) := by
  let ψ : D.smoothFunctions := ⟨D.adelicFunctionEquiv φ, hs⟩
  let S := Submodule.span ℂ (Set.range fun k : D.infiniteArchimedeanCompact C =>
    fun g : AdelicGroupPoints ℚ D.rationalGroupScheme =>
      φ (g * AdelicGroupPoints.ofInfinite ℚ _ k))
  have : FiniteDimensional ℂ S := IsInfiniteSubgroupFiniteFunction.mono D hle hK
  have hle' : (orbitSpan (D.archimedeanTranslation C) ψ).map D.smoothFunctions.subtype ≤
      S.map (D.adelicFunctionEquiv : _ →ₗ[ℂ] _) := by
    rw [orbitSpan, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    obtain ⟨k₀, hk₀, t, ht, hk⟩ := D.exists_archimedeanCompact_mul_positiveRealScalar C k.2
    have hmem : D.infiniteAdelicPointsContinuousEquiv.symm k₀ ∈
        D.infiniteArchimedeanCompact C := by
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
    Submodule.finiteDimensional_of_le hle'
  exact Module.Finite.equiv
    (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).symm

/-- **Group-scheme automorphic functions are automorphic forms on `GG`.** For a division datum,
a function on the adelic points of the similitude group scheme that is left invariant under
`A_G G(ℚ)`, smooth, finite under a subgroup `Kinf` of the infinite adelic points containing the
compact part of `K_∞`, and `𝔷`-finite transports to an automorphic form on
`GG(ℝ) × GG(𝔸_f)`. -/
theorem adelicFunctionEquiv_mem_automorphicForms_of_le (hD : D.IsDivision)
    (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
    (hcalc : AdelicDifferentialCommutator ℚ D.rationalGroupScheme hsmooth)
    {Kinf : Subgroup (InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme)}
    (hle : D.infiniteArchimedeanCompact C ≤ Kinf)
    {φ : AdelicGroupPoints ℚ D.rationalGroupScheme → ℂ}
    (hA : IsLeftInvariantUnder ℚ D.rationalGroupScheme
      (canonicalRationalSubgroup ℚ D.rationalGroupScheme) φ)
    (hsm : IsAdelicSmoothFunction ℚ D.rationalGroupScheme φ)
    (hK : IsInfiniteSubgroupFiniteFunction ℚ D.rationalGroupScheme Kinf φ)
    (hZ : IsCenterFiniteFunction ℚ D.rationalGroupScheme hsmooth hcalc φ) :
    D.adelicFunctionEquiv φ ∈ D.automorphicForms C := by
  have hs := D.adelicFunctionEquiv_mem_smoothFunctions hsm.2.1
  rw [mem_automorphicForms_iff]
  refine ⟨hs, ?_, ?_, D.isFiniteVector_archimedeanTranslation_of_le C hD hle hA hK hs, ?_⟩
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

end Langlands.Shimura.CentralSimpleUnitaryData
