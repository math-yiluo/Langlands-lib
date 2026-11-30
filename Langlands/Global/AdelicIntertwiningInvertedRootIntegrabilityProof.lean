import Langlands.Global.AdelicIntertwiningInvertedRootHeight
import Langlands.Global.AdelicIntertwiningInvertedRootIntegrabilityStatement
import Langlands.Global.AdelicIntertwiningReflectedRegionProof
import Langlands.Global.AdelicWeylParameterEquivalence

/-! # Convergence of intertwining integrals on the inverted-root tube -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  Langlands.Aubert.General.RationalPointFamily

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

set_option maxHeartbeats 1000000 in
/-- **Convergence of intertwining integrals on the inverted-root tube** (Bernstein–Lapid §2.2;
Mœglin–Waldspurger II.1.6 (iv)). The integrand at a parameter `μ` that is regular for the roots
inverted by `n` is dominated by a constant multiple of the integrand at one fixed parameter `ν₀`
of the reflected regular region, where the integral converges absolutely. -/
theorem intertwiningInvertedRootIntegrability :
    IntertwiningInvertedRootIntegrabilityStatement.{u} := by
  intro F _ _ G _ _ _ 𝓕 _ _ K h₀ hKmax _ N d rho hsmooth hrho I' J n c hw φ' hφ'
  classical
  let hK : ∀ Q, IsIwasawaCompact (𝓕.p Q) K := fun Q => 𝓕.isIwasawaCompact_of_minimal h₀ Q
  let : Smooth G.X.hom := 𝓕.connectedReductive.smooth
  have : IsIso (subgroupMultiplication (𝓕.l J) (𝓕.iU J)) :=
    Langlands.Plancherel.parabolicRadical_isIso_subgroupMultiplication (𝓕.rootPresentation J)
      𝓕.connectedReductive (𝓕.isUnipotentRadical J)
  let π' := leviRetraction (𝓕.l J) (𝓕.iU J) (𝓕.isUnipotentRadical J).1.isNormal
  have hπ' : 𝓕.l J ≫ π' = 𝟙 _ := levi_comp_leviRetraction _ _ _
  have hA := (𝓕.isCompatible I').splitComponent.isCentralSplitTorus.1.1
  have hA' := (𝓕.isCompatible J).splitComponent.isCentralSplitTorus.1.1
  have hT := 𝓕.maximalSplit.isSplitSubtorus.1
  have hφA : IsAutomorphicFunctionOn F G hsmooth (adelicDifferentialCommutator_of_smooth F G hsmooth)
      (parabolicQuotientSubgroup F (𝓕.p I') (𝓕.iU I') (𝓕.l I'))
      (K.comap (ofInfinite F G).toMonoidHom) rho φ' := hφ'
  -- Absolute convergence on the reflected regular region.
  obtain ⟨Rr, hRr⟩ := intertwiningReflectedRegionIntegrability F G (𝓕.P I') (𝓕.M I') (𝓕.U I')
    (𝓕.P J) (𝓕.M J) (𝓕.U J) (𝓕.A I') (𝓕.A J) (𝓕.p I') (𝓕.iU I') (𝓕.l I') (𝓕.a I')
    (𝓕.rootPresentation I') hA hT (𝓕.p J) (𝓕.iU J) (𝓕.l J) (𝓕.a J) (𝓕.rootPresentation J)
    hA' hT π' n.val c 𝓕.connectedReductive (𝓕.isUnipotentRadical I') (𝓕.isUnipotentRadical J)
    hπ' hw K (hK I') (hK J) rho hsmooth (adelicDifferentialCommutator_of_smooth F G hsmooth) φ'
    hKmax hrho hφA
  -- A fixed parameter `ν₀` of the reflected regular region.
  obtain ⟨τ, hτ⟩ := (𝓕.rootPresentation J).exists_regularParameter hA' hT Rr
  let : IsIso c := hw.isIso
  obtain ⟨Weyl, hWeyl⟩ := exists_weylParameter_linearEquiv (𝓕.l I') (𝓕.l J)
    (𝓕.isCompatible I').levi (𝓕.isCompatible J).levi c π' hπ'
  let ν₀ := Weyl.symm (-τ)
  have hν₀ : weylParameter (𝓕.l I') c π' ν₀ = -τ := by
    rw [← hWeyl]
    exact Weyl.apply_symm_apply (-τ)
  have hint₀ := hRr ν₀ (by rw [hν₀, neg_neg]; exact hτ)
  -- Height powers at `n⁻¹ v` through the inverted roots.
  obtain ⟨k, β, Cb, hβ, hform⟩ := 𝓕.exists_norm_heightPower_inv_eq_exp_sum hK n hw
  let L : Fin k → ComplexCharacterParameter F (𝓕.P I') → ℝ := fun s lam =>
    (𝓕.rootPresentation I').realRootFunctional hA hT (β s) (parameterRealPart F (𝓕.P I') lam)
  refine ⟨∑ s, |L s ν₀|, fun lam hlam g => ?_⟩
  have hd : ∀ s, L s ν₀ ≤ L s lam := fun s =>
    ((le_abs_self _).trans (Finset.single_le_sum (f := fun s => |L s ν₀|)
      (fun s _ => abs_nonneg _) (Finset.mem_univ s))).trans (hlam (β s) (hβ s)).le
  -- Measurability of the integrand.
  let j := 𝓕.iU J ≫ 𝓕.p J
  let W := innerAdelicPoint F G n.val
  let Vₐ := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j)
  let Γ := intertwiningRationalSubgroup F (𝓕.p I') (𝓕.iU I') j W
  let hClosed := AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
  let : IsClosed (Vₐ : Set (AdelicGroupPoints F G)) := hClosed
  let : LocallyCompactSpace Vₐ := hClosed.locallyCompactSpace
  let : PolishSpace Vₐ := hClosed.polishSpace
  let : BorelSpace (LeftCosetSpace Γ) := LeftCosetSpace.discreteQuotientBorelSpace Γ
    (isDiscrete_intertwiningRationalSubgroup F (𝓕.p I') (𝓕.iU I') j W)
  have hInv : IsLeftInvariantUnder F G (parabolicUnipotentImage F (𝓕.p I') (𝓕.iU I')) φ' :=
    fun x hx g => hφA.1 x (Subgroup.mem_sup_left hx) g
  have hmeas : AEStronglyMeasurable
      ((hK I').intertwiningIntegrand (𝓕.iU I') j n.val φ' lam g)
      (intertwiningMeasure F (𝓕.p I') (𝓕.iU I') j W) :=
    ((hK I').continuous_intertwiningIntegrand (𝓕.iU I') j n.val
      (𝓕.isUnipotentRadical I').1.isUnipotent hInv hφA.2.1.1 lam g).aestronglyMeasurable
  -- Right translation by `g` and by `g⁻¹`.
  obtain ⟨m, ⟨coords⟩⟩ := exists_complexParameterEquiv 𝓕.connectedReductive
    (𝓕.isCompatible I').parabolic
  obtain ⟨E₁, hE₁, hR₁⟩ := (hK I').exists_norm_heightPower_mul_le (C := {g})
    isCompact_singleton coords.toLinearMap (isCompact_singleton (x := coords.symm lam))
  obtain ⟨E₂, hE₂, hR₂⟩ := (hK I').exists_norm_heightPower_mul_le (C := {g⁻¹})
    isCompact_singleton coords.toLinearMap (isCompact_singleton (x := coords.symm ν₀))
  let D := Real.exp (∑ s, Cb s * (L s lam - L s ν₀))
  let C₀ := E₁ * D * E₂
  refine ((hint₀ g).norm.const_mul C₀).mono' hmeas (Eventually.of_forall fun x => ?_)
  let v : Vₐ := Quotient.out x
  obtain ⟨u, hu⟩ := v.property
  change map F (𝓕.U J) G j u = v.val at hu
  obtain ⟨κ, hκ, hκform⟩ := hform u
  set y := W⁻¹ * v.val with hy
  have hyu : y = W⁻¹ * map F (𝓕.U J) G (𝓕.iU J ≫ 𝓕.p J) u := by rw [hy, ← hu]
  have hlamy : ‖(hK I').heightPower lam y‖ ≤ D * ‖(hK I').heightPower ν₀ y‖ := by
    rw [hyu, hκform lam, hκform ν₀]
    change Real.exp (∑ s, κ s * L s lam) ≤ D * Real.exp (∑ s, κ s * L s ν₀)
    rw [← Real.exp_add, ← Finset.sum_add_distrib]
    apply Real.exp_le_exp.mpr
    apply Finset.sum_le_sum
    intro s _
    have h := mul_le_mul_of_nonneg_right (hκ s) (sub_nonneg.mpr (hd s))
    linarith
  have hlam1 : ‖(hK I').heightPower lam (y * g)‖ ≤ E₁ * ‖(hK I').heightPower lam y‖ := by
    have h := hR₁ y g (Set.mem_singleton g) (coords.symm lam) (Set.mem_singleton _)
    simpa only [LinearEquiv.coe_coe, coords.apply_symm_apply] using h
  have hν1 : ‖(hK I').heightPower ν₀ y‖ ≤ E₂ * ‖(hK I').heightPower ν₀ (y * g)‖ := by
    have h := hR₂ (y * g) g⁻¹ (Set.mem_singleton _) (coords.symm ν₀) (Set.mem_singleton _)
    simpa only [LinearEquiv.coe_coe, coords.apply_symm_apply, mul_inv_cancel_right] using h
  have hchain : ‖(hK I').heightPower lam (y * g)‖ ≤ C₀ * ‖(hK I').heightPower ν₀ (y * g)‖ :=
    calc _ ≤ E₁ * ‖(hK I').heightPower lam y‖ := hlam1
      _ ≤ E₁ * (D * ‖(hK I').heightPower ν₀ y‖) := mul_le_mul_of_nonneg_left hlamy hE₁.le
      _ ≤ E₁ * (D * (E₂ * ‖(hK I').heightPower ν₀ (y * g)‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hν1 (Real.exp_nonneg _)) hE₁.le
      _ = C₀ * ‖(hK I').heightPower ν₀ (y * g)‖ := by dsimp only [C₀]; ring
  change ‖φ' (y * g) * (hK I').heightPower lam (y * g)‖ ≤
    C₀ * ‖φ' (y * g) * (hK I').heightPower ν₀ (y * g)‖
  rw [norm_mul, norm_mul]
  exact (mul_le_mul_of_nonneg_left hchain (norm_nonneg _)).trans_eq (by ring)

end Langlands.Global
