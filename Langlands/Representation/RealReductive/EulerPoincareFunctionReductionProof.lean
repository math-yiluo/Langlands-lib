import Langlands.Representation.RealReductive.CartanTubeNeighborhoodStatement
import Langlands.Representation.RealReductive.CasimirMultiplierShift
import Langlands.Representation.RealReductive.CasimirMultiplierTrace
import Langlands.Representation.RealReductive.CasimirTensorData
import Langlands.Representation.RealReductive.EulerPoincareCasimirVanishing
import Langlands.Representation.RealReductive.EulerPoincareDensityKFinite
import Langlands.Representation.RealReductive.EulerPoincareFunctionCasimirFormStatement
import Langlands.Representation.RealReductive.EulerPoincareFunctionReductionStatement
import Langlands.Representation.RealReductive.FiniteLengthTraceExtension
import Langlands.Representation.RealReductive.TraceCasimirFormStatement

/-!
# Euler–Poincaré functions from Casimir multipliers: the proof

Let `F` be a finite-dimensional representation of `G` and `h` its Euler–Poincaré density, a
`K`-finite density on `K` (`RealReductiveGroup.isKFiniteDensity_eulerPoincareDensity`). Let
`w₁, …, w_m` be the eigenvalues of the Casimir operator `Ω` on the Harish-Chandra module of `F`.
For each `wᵢ`, clause (M4) of `KFiniteMultiplierStatement` gives a multiplier `βᵢ` of radius
as small as wanted whose transform is `1` at every infinitesimal character `χ` with
`χ(Ω) = wᵢ`. With `γᵢ = βᵢ` shifted by the other eigenvalues (`CasimirMultiplier.shiftList`), so
that `H_{γᵢ}(z) = ∏_{j ≠ i} (z − w_j) · H_{βᵢ}(z)`, the function
`f = ∑ᵢ cᵢ M(γᵢ)(h dk)`, `cᵢ = ∏_{j ≠ i} (wᵢ − w_j)⁻¹`, is bi-`K`-finite and supported in a small
Cartan tube (clause (M3)).

For an irreducible admissible `π` with infinitesimal character `χ` and `z = χ(Ω)`, clause (M1)
gives `π(M(γᵢ)(h dk)) = H_{γᵢ}(z) π(h dk)` on the Harish-Chandra vectors, so
`tr π(f) = (∑ᵢ cᵢ H_{γᵢ}(z)) tr π(h dk)` (`hasTraceOn_top_of_densityOperator`). If `z` is an
eigenvalue `wᵢ`, the Lagrange sum is `1` (`sum_lagrange_mul_eq_one`); otherwise
`tr π(h dk) = ep(π ⊗ F) = 0` by the Euler–Poincaré principle and Wigner's lemma
(`RealReductiveGroup.eulerPoincare_eq_zero_of_casimirOperator`). In both cases
`tr π(f) = tr π(h dk)`, and this extends from irreducible modules to modules of finite length
(`hasTraceOn_top_of_hasFiniteLength`), where the principle gives `tr π(h dk) = ep(π ⊗ F)`.

This is the argument of Clozel–Delorme (Invent. Math. 77 (1984)) and Labesse (1991,
Proposition 12), with Casimir multipliers in place of the Paley–Wiener theorem.
-/

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory Filter Langlands.Archimedean
open scoped TensorProduct Manifold ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

set_option autoImplicit false

universe u v w w₂

/-- **Lagrange interpolation at the nodes `E`**: if `z ∈ E` and `β z = 1`, then
`∑_{w ∈ E} (∏_{w' ≠ w} (w − w'))⁻¹ ∏_{w' ≠ w} (z − w') β(w) = 1`. -/
theorem sum_lagrange_mul_eq_one (E : Finset ℂ) {z : ℂ} (hz : z ∈ E) (β : ℂ → ℂ) (hβ : β z = 1) :
    ∑ w ∈ E, (∏ w' ∈ E.erase w, (w - w'))⁻¹ * ((∏ w' ∈ E.erase w, (z - w')) * β w) = 1 := by
  rw [Finset.sum_eq_single z]
  · rw [hβ, mul_one, inv_mul_cancel₀]
    exact Finset.prod_ne_zero_iff.mpr fun w' hw' =>
      sub_ne_zero.mpr (Finset.ne_of_mem_erase hw').symm
  · intro w _ hwz
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hwz, hz⟩) (sub_self z), zero_mul,
      mul_zero]
  · intro hz'
    exact absurd hz hz'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace RealReductiveGroup

/-- **Euler–Poincaré functions from the multipliers, for a given Casimir form.** Given the
multipliers, the Euler–Poincaré principle and inner type, a Casimir form `B` with an adapted
basis `Y` orthonormal for the trace form, and `ε > 0` such that the Cartan tubes of `B` of
radius `< ε` lie in `W`, there is a bi-`K`-finite test function supported in `W` whose trace on
every admissible representation of finite length is the Euler–Poincaré number. -/
theorem exists_eulerPoincareFunction_of_casimirForm (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)]
    (hM : KFiniteMultiplierStatement.{u, v, w} R)
    (hEP : EulerPoincarePrincipleStatement.{u, v, w, w₂} R) (hR : R.IsInnerType)
    (B : R.CasimirForm) {N : ℕ} {Y : Module.Basis (Fin N) ℝ R.lieAlgebra} {s : Fin N → ℝ}
    (hY : ∀ a b, R.lieTraceForm (Y a) (Y b) = if a = b then 1 else 0)
    (hs : ∀ a, (s a = 1 ∧ Y a ∈ R.pSpace) ∨ (s a = -1 ∧ Y a ∈ R.realKAlgebra))
    (hB : B.IsAdaptedBasis Y s) (hΩ : R.casimir Y s ∈ R.envelopingCenter)
    (F : HilbertRepresentation.{v, w₂} G) [FiniteDimensional ℂ F.Space]
    (ρF : Representation ℂ R.maximalCompact (harishChandraSpace R F.toFrechet))
    (dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R F.toFrechet))
    (hF : IsHarishChandraModuleOf R F.toFrechet ρF dF)
    (μ : Measure (⊤ : Subgroup G)) [μ.IsHaarMeasure] (W : Set G) (ε : ℝ) (hε : 0 < ε)
    (hW : ∀ r : ℝ, |r| < ε → R.cartanTube B r ⊆ W) :
    ∃ f ∈ R.biKFiniteTestFunctions, tsupport f ⊆ W ∧
      ∀ (V : HilbertRepresentation.{v, w} G), IsAdmissibleLC V.action R.maximalCompact →
      ∀ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
        (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet))
        (h : IsHarishChandraModuleOf R V.toFrechet ρ dπ),
        (GKModule.ofRepresentation V.toFrechet ρ dπ h).HasFiniteLength →
        HasTraceOn V.action (⊤ : Subgroup G) μ f (R.eulerPoincare ρ dπ ρF dF) := by
  classical
  obtain ⟨M, M', hM1, -, -, -, -, -, hM3, hM4⟩ := hM SmoothKAutomorphism.refl (Or.inl rfl)
    LinearMap.id (fun _ => rfl) B (fun _ _ => rfl) Y s hB hΩ μ inferInstance
  -- the Euler–Poincaré density as an element of the algebra of `K`-finite distributions
  have hh : R.IsKFiniteDensity (R.eulerPoincareDensity F) :=
    R.isKFiniteDensity_eulerPoincareDensity F
  let a₀ : R.kFiniteDistributionAlgebra :=
    ⟨R.densityOperator (R.eulerPoincareDensity F),
      R.densityOperator_mem_kFiniteDistributionAlgebra hh⟩
  -- the eigenvalues of the Casimir operator on `F`
  have : FiniteDimensional ℂ F.toFrechet.Space := inferInstanceAs (FiniteDimensional ℂ F.Space)
  let E : Finset ℂ := eigenvalueFinset (casimirOperator (R.casimirLeft Y s) (R.casimirRight Y) dF)
  -- a multiplier of small radius for each eigenvalue
  have hβ : ∀ w₀ : ℂ, ∃ β : CasimirMultiplier, |β.radius| < ε ∧
      ∀ χ : R.envelopingCenter →ₐ[ℂ] ℂ, χ ⟨R.casimir Y s, hΩ⟩ = w₀ →
        β.transform (χ ⟨R.casimir Y s, hΩ⟩) = 1 := by
    intro w₀
    obtain ⟨α, hα, hα1, -⟩ := hM4 w₀
    obtain ⟨j, hj⟩ := (hα.eventually (gt_mem_nhds hε)).exists
    exact ⟨α j, by rwa [abs_of_nonneg (α j).radius_nonneg], hα1 j⟩
  choose β hβr hβ1 using hβ
  let γ : ℂ → CasimirMultiplier := fun w => (β w).shiftList (E.erase w).toList
  let cw : ℂ → ℂ := fun w => (∏ w' ∈ E.erase w, (w - w'))⁻¹
  let f : R.biKFiniteTestFunctions := ∑ w ∈ E, cw w • M (γ w) a₀
  have hfun : (f : G → ℂ) = ∑ w ∈ E, cw w • (M (γ w) a₀ : G → ℂ) := by
    simp only [f, Submodule.coe_sum, Submodule.coe_smul]
  refine ⟨f, f.2, ?_, ?_⟩
  · -- the support
    have hsub : ∀ w ∈ E, tsupport (M (γ w) a₀ : G → ℂ) ⊆ W := fun w _ =>
      (hM3 (γ w) a₀).trans (by rw [CasimirMultiplier.shiftList_radius]; exact hW _ (hβr w))
    refine (closure_minimal ?_ (isClosed_biUnion_finset fun w _ => isClosed_tsupport _)).trans
      (Set.iUnion₂_subset hsub)
    intro x hx
    by_contra hxT
    apply hx
    rw [hfun, Finset.sum_apply]
    refine Finset.sum_eq_zero fun w hw => ?_
    rw [Pi.smul_apply, image_eq_zero_of_notMem_tsupport fun h => hxT (Set.mem_biUnion hw h),
      smul_zero]
  · -- the traces
    intro V hadm ρ dπ hV hfin
    refine hasTraceOn_top_of_hasFiniteLength R μ f.2 (R.eulerPoincareDensity F) ?_ V hadm ρ dπ hV
      hfin _ (hEP F inferInstance ρF dF hF V hadm ρ dπ hV hfin)
    intro V hadm ρ dπ hV hirr c hc
    obtain ⟨χ, hχ⟩ := exists_hasSpecifiedInfinitesimalCharacter_of_isIrreducible R hR hV hirr hadm
    have hterm : ∀ w ∈ E, HasTraceOn V.action ⊤ μ (cw w • (M (γ w) a₀ : G → ℂ))
        (cw w * ((γ w).transform (χ ⟨R.casimir Y s, hΩ⟩) * c)) := by
      intro w _
      obtain ⟨hcont, hcs⟩ :=
        continuous_hasCompactSupport_of_mem_smoothTestFunctions R (M (γ w) a₀).2.1
      refine HasTraceOn.const_smul _ (hasTraceOn_top_of_densityOperator R V μ hcont hcs hh.1 _ ?_ hc)
      intro T hT x y hxy
      exact (hM1 V hadm ρ dπ hV χ hχ (γ w)).1 a₀ T hT x y hxy
    have hsum := HasTraceOn.sum E hterm
    rw [← hfun] at hsum
    convert hsum using 1
    by_cases hzE : χ ⟨R.casimir Y s, hΩ⟩ ∈ E
    · have hl := sum_lagrange_mul_eq_one E hzE
        (fun w => (β w).transform (χ ⟨R.casimir Y s, hΩ⟩)) (hβ1 _ χ rfl)
      have hγ : ∀ w, (γ w).transform (χ ⟨R.casimir Y s, hΩ⟩) =
          (∏ w' ∈ E.erase w, (χ ⟨R.casimir Y s, hΩ⟩ - w')) *
            (β w).transform (χ ⟨R.casimir Y s, hΩ⟩) := fun w => by
        rw [CasimirMultiplier.transform_shiftList, Finset.prod_map_toList]
      simp only [hγ]
      calc c = 1 * c := (one_mul c).symm
        _ = _ := by
          rw [← hl, Finset.sum_mul]
          refine Finset.sum_congr rfl fun w _ => ?_
          ring
    · have hc0 : c = 0 := by
        have hep := hEP F inferInstance ρF dF hF V hadm ρ dπ hV
          (GKModule.hasFiniteLength_of_isIrreducible hirr)
        rw [hc.eq hep]
        refine R.eulerPoincare_eq_zero_of_casimirOperator ρ dπ ρF dF hV.2.2.2.2.2 hF.2.2.2.2.2
          (R.casimirLeft Y s) (R.casimirRight Y) (sum_casimirLeft_tmul_comm Y s)
          (sum_lie_casimirLeft_tmul_eq_zero hY hs) (sum_pairAdjoint_casimirLeft_tmul hY hs)
          (χ ⟨R.casimir Y s, hΩ⟩) ?_ (eq_zero_of_not_mem_eigenvalueFinset hzE)
        rw [casimirOperator_casimirLeft]
        exact hχ ⟨R.casimir Y s, hΩ⟩
      simp [hc0]

end RealReductiveGroup

/-- **Euler–Poincaré functions from the multipliers**, given the trace Casimir form and small
Cartan tubes in neighbourhoods of `K`. -/
theorem eulerPoincareFunctionReduction_of_traceCasimirForm (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)]
    (hT : TraceCasimirFormStatement R) (hC : CartanTubeNeighborhoodStatement R) :
    EulerPoincareFunctionReductionStatement.{u, v, w, w₂} R := by
  intro hM hEP hR F hF ρF dF hFh μ hμ W hW
  obtain ⟨B, hBform⟩ := hT
  obtain ⟨N, Y, s, hY, hs⟩ := R.exists_adapted_orthonormal_basis
  have hdag : ∀ a, R.dagger (Y a : 𝔸) = s a • (Y a : 𝔸) := fun a => by
    rcases hs a with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, one_smul]
      exact h2
    · rw [h1, neg_one_smul]
      exact R.mem_realKAlgebra.mp h2
  have hs2 : ∀ a, s a * s a = 1 := fun a => by
    rcases hs a with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> norm_num
  have hΩ := RealReductiveGroup.casimir_mem_envelopingCenter hY hdag hs2
  have hB := B.isAdaptedBasis_of_lieTraceForm hBform hY hdag hs2
  obtain ⟨ε, hε, hεW⟩ := hC B W hW
  have := hF
  have := hμ
  obtain ⟨f, hf, hfW, htr⟩ := R.exists_eulerPoincareFunction_of_casimirForm hM hEP hR B hY hs hB
    hΩ F ρF dF hFh μ W ε hε hεW
  obtain ⟨hsm, W', hW'fg, hW'⟩ := hf
  obtain ⟨hsmooth, hcs⟩ := R.mem_smoothTestFunctions.mp hsm
  refine ⟨f, hsmooth, hcs, hfW, ?_, htr⟩
  refine Submodule.FG.of_le hW'fg (Submodule.span_le.mpr ?_)
  rintro _ ⟨p, rfl⟩
  exact hW' p

/-- **`EulerPoincareFunctionCasimirFormStatement` holds**: the trace Casimir form and small
Cartan tubes give `EulerPoincareFunctionReductionStatement`
(`eulerPoincareFunctionReduction_of_traceCasimirForm`). -/
theorem eulerPoincareFunctionCasimirForm (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)] :
    EulerPoincareFunctionCasimirFormStatement.{u, v, w, w₂} R :=
  fun hT hC => eulerPoincareFunctionReduction_of_traceCasimirForm.{u, v, w, w₂} R hT hC

end Langlands.RealReductive
