import Langlands.Representation.RealReductive.ProductExpChart
import Langlands.Geometry.Manifold.LinearLieGroup.ProductCoordinates
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Exponential coordinates through products of one-parameter subgroups

For a basis `Y₀, …, Y_{N-1}` of the Lie algebra `𝔤` of a linear real reductive group `G`, the
exponential coordinates `z ↦ exp (∑ᵢ zᵢ Yᵢ)` near `0` factor through the coordinates of the second
kind `s ↦ exp (s₀ Y₀) ⋯ exp (s_{N-1} Y_{N-1})` (`RealReductiveGroup.productChart`) by a real
analytic change of variables `ψ` with `ψ 0 = 0` (`exists_analyticAt_productChart_inverse`).

The transition map `prodExpCoord` from coordinates of the second kind to logarithmic coordinates
is real analytic at `0` (`analyticAt_prodExpCoord_zero`: it is a composite of the exponential
series, products, the local logarithm, which is analytic at `1` by the analytic inverse function
theorem, and linear maps), and its derivative there is the identity. Its local inverse is
therefore analytic (`exists_analyticAt_localInverse`, from the analytic inverse function theorem
`OpenPartialHomeomorph.analyticAt_symm'` of Mathlib), and it is the change of variables `ψ`.
-/

noncomputable section
set_option autoImplicit false

open Set Filter Topology

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Analytic local inverse.** A map `Φ : E → E` of a real Banach space that is analytic at `0`,
fixes `0` and has derivative the identity at `0` has a right inverse `ψ` near `0` that is analytic
at `0` and fixes `0`. -/
theorem exists_analyticAt_localInverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Φ : E → E} (hΦ : AnalyticAt ℝ Φ 0) (h0 : Φ 0 = 0)
    (hd : HasFDerivAt Φ (ContinuousLinearMap.id ℝ E) 0) :
    ∃ ψ : E → E, AnalyticAt ℝ ψ 0 ∧ ψ 0 = 0 ∧ ∀ᶠ y in 𝓝 0, Φ (ψ y) = y := by
  have hs : HasStrictFDerivAt Φ ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) 0 := by
    have h := hΦ.hasStrictFDerivAt
    rw [hd.fderiv] at h
    exact h
  have hF : ⇑(hs.toOpenPartialHomeomorph Φ) = Φ := hs.toOpenPartialHomeomorph_coe
  refine ⟨hs.localInverse Φ _ 0, ?_, ?_, ?_⟩
  · have h := (hs.toOpenPartialHomeomorph Φ).analyticAt_symm' (i := ContinuousLinearEquiv.refl ℝ E)
      hs.mem_toOpenPartialHomeomorph_source (by rw [hF]; exact hΦ)
      (by rw [hF, hd.fderiv]; rfl)
    rw [hF, h0] at h
    exact h
  · have h := hs.localInverse_apply_image
    rwa [h0] at h
  · have h := hs.eventually_right_inverse
    rwa [h0] at h

end Langlands.RealReductive

namespace Langlands.LinearLieGroup

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]

omit [FiniteDimensional ℝ 𝔸] in
/-- The local logarithm `(expPartialHomeomorph 𝔸).symm` is real analytic at `1`. -/
theorem analyticAt_expSymm_one : AnalyticAt ℝ (expPartialHomeomorph 𝔸).symm 1 := by
  refine (expPartialHomeomorph 𝔸).analyticAt_symm (i := ContinuousLinearEquiv.refl ℝ 𝔸)
    (one_mem_expPartialHomeomorph_target 𝔸) ?_ ?_
  · rw [expPartialHomeomorph_symm_one, coe_expPartialHomeomorph]
    exact NormedSpace.exp_analytic (𝕂 := ℝ) 0
  · rw [expPartialHomeomorph_symm_one, coe_expPartialHomeomorph,
      (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := 𝔸)).fderiv]
    ext; simp

omit [FiniteDimensional ℝ 𝔸] in
/-- The ordered product `t ↦ ∏ᵢ exp (tᵢ Xᵢ)` is real analytic. -/
theorem analyticAt_prodExpVal {d : ℕ} (X : Fin d → 𝔸) (t : Fin d → ℝ) :
    AnalyticAt ℝ (prodExpVal X) t := by
  have e : prodExpVal X = fun t =>
      ((List.ofFn fun i (t : Fin d → ℝ) => NormedSpace.exp (t i • X i)).map fun f => f t).prod := by
    funext t
    rw [List.map_ofFn]
    rfl
  rw [e]
  refine Langlands.RealReductive.analyticAt_list_prod _ t fun f hf => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
  exact (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp
    (((ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ).analyticAt t).smul analyticAt_const)

/-- The transition map `prodExpCoord b` from coordinates of the second kind to logarithmic
coordinates is real analytic at `0`. -/
theorem analyticAt_prodExpCoord_zero {𝔤 : Submodule ℝ 𝔸} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ 𝔤) : AnalyticAt ℝ (prodExpCoord b) 0 := by
  have h1 : AnalyticAt ℝ (expPartialHomeomorph 𝔸).symm
      (prodExpVal (fun i => (b i : 𝔸)) 0) := by
    rw [prodExpVal_zero]; exact analyticAt_expSymm_one
  have hL : AnalyticAt ℝ (fun w : 𝔸 => b.equivFun.toContinuousLinearEquiv
      (subspaceProj 𝔤 w)) ((expPartialHomeomorph 𝔸).symm (prodExpVal (fun i => (b i : 𝔸)) 0)) :=
    (((b.equivFun.toContinuousLinearEquiv : 𝔤 →L[ℝ] (Fin d → ℝ)).comp
      (subspaceProj 𝔤)).analyticAt _)
  have h2 : AnalyticAt ℝ ((expPartialHomeomorph 𝔸).symm ∘ prodExpVal (fun i => (b i : 𝔸))) 0 :=
    h1.comp (analyticAt_prodExpVal _ 0)
  have h3 := AnalyticAt.comp_of_eq hL h2 rfl
  exact h3

end Langlands.LinearLieGroup

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

namespace RealReductiveGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- The product `exp (s₀ Y₀) ⋯ exp (s_{n-1} Y_{n-1})`, computed in `𝔸`. -/
theorem coe_toUnits_productChart {n : ℕ} (Y : Fin n → R.lieAlgebra) (s : Fin n → ℝ) :
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    ((R.toUnits (R.productChart Y s) : 𝔸ˣ) : 𝔸) =
      Langlands.LinearLieGroup.prodExpVal (fun i => (Y i : 𝔸)) s := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let φ : G →* 𝔸 := (Units.coeHom 𝔸).comp R.toUnits
  change φ (R.productChart Y s) = _
  rw [productChart, map_list_prod, chartFactors, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun k => ?_))
  simp [φ]

/-- **Exponential coordinates through coordinates of the second kind.** For a basis `Y` of `𝔤`
there is a map `ψ : ℝ^N → ℝ^N`, real analytic at `0` with `ψ 0 = 0`, such that
`exp (∑ᵢ zᵢ Yᵢ) = exp (ψ(z)₀ Y₀) ⋯ exp (ψ(z)_{N-1} Y_{N-1})` for all `z` near `0`. -/
theorem exists_analyticAt_productChart_inverse {N : ℕ}
    (Y : Module.Basis (Fin N) ℝ R.lieAlgebra) :
    ∃ ψ : (Fin N → ℝ) → (Fin N → ℝ), AnalyticAt ℝ ψ 0 ∧ ψ 0 = 0 ∧
      ∀ᶠ z in 𝓝 0, R.exp (∑ i, z i • Y i) = R.productChart Y (ψ z) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  have h := R.isExpLieAlgebra
  let b : Module.Basis (Fin N) ℝ R.lieAlgebra.toSubmodule := Y
  obtain ⟨ψ, hψa, hψ0, hψ⟩ := exists_analyticAt_localInverse
    (Langlands.LinearLieGroup.analyticAt_prodExpCoord_zero b)
    (Langlands.LinearLieGroup.prodExpCoord_zero b)
    ((Langlands.LinearLieGroup.hasFDerivAt_prodExpCoord_zero b).congr_fderiv (by ext; simp))
  refine ⟨ψ, hψa, hψ0, ?_⟩
  have hN : ∀ᶠ z in 𝓝 (0 : Fin N → ℝ),
      Langlands.LinearLieGroup.prodExpVal (fun i => (b i : 𝔸)) (ψ z) ∈ h.nhdOne := by
    have hc : ContinuousAt (fun z => Langlands.LinearLieGroup.prodExpVal
        (fun i => (b i : 𝔸)) (ψ z)) 0 :=
      (Langlands.LinearLieGroup.contDiff_prodExpVal _).continuous.continuousAt.comp
        hψa.continuousAt
    refine hc.preimage_mem_nhds (h.isOpen_nhdOne.mem_nhds ?_)
    simp only [hψ0, Langlands.LinearLieGroup.prodExpVal_zero]
    exact h.one_mem_nhdOne
  filter_upwards [hψ, hN] with z hz hzN
  set g := Langlands.LinearLieGroup.prodExpVal (fun i => (b i : 𝔸)) (ψ z) with hg
  have hgc : ((R.toUnits (R.productChart Y (ψ z)) : 𝔸ˣ) : 𝔸) = g :=
    R.coe_toUnits_productChart Y (ψ z)
  let x : R.toUnits.range := ⟨R.toUnits (R.productChart Y (ψ z)), ⟨_, rfl⟩⟩
  have hxN : ((x : 𝔸ˣ) : 𝔸) ∈ h.nhdOne := by
    show ((R.toUnits (R.productChart Y (ψ z)) : 𝔸ˣ) : 𝔸) ∈ h.nhdOne
    rw [hgc]; exact hzN
  have hmem : (Langlands.LinearLieGroup.expPartialHomeomorph 𝔸).symm g ∈
      R.lieAlgebra.toSubmodule := by
    have := h.symm_mem_lie hxN
    rwa [show ((x : 𝔸ˣ) : 𝔸) = g from hgc] at this
  have hlog : (Langlands.LinearLieGroup.expPartialHomeomorph 𝔸).symm g =
      ∑ i, z i • (Y i : 𝔸) := by
    have hz' : b.equivFun (Langlands.LinearLieGroup.subspaceProj R.lieAlgebra.toSubmodule
        ((Langlands.LinearLieGroup.expPartialHomeomorph 𝔸).symm g)) = z := hz
    have hp : Langlands.LinearLieGroup.subspaceProj R.lieAlgebra.toSubmodule
        ((Langlands.LinearLieGroup.expPartialHomeomorph 𝔸).symm g) = b.equivFun.symm z := by
      rw [← hz', LinearEquiv.symm_apply_apply]
    have := congrArg Subtype.val hp
    rw [Langlands.LinearLieGroup.subspaceProj_of_mem hmem] at this
    rw [this, Module.Basis.equivFun_symm_apply]
    simp [b]
  apply R.toUnits_injective
  apply Units.ext
  rw [hgc, R.coe_toUnits_exp, ← h.exp_symm hzN, hlog]
  simp
