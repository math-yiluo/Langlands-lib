import Langlands.Global.AdelicWeylIdentityFourierEvaluation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Vanishing of the spatial polynomial from the tested Weyl limit -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter MeasureTheory
open scoped CategoryTheory.MonObj ContDiff NNReal Topology

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (P : StandardIndex F G fam.i fam.ν)
  {n : ℕ} {Label : Type*} [Fintype Label]
  (spectral : Measure (fam.relativeSimpleRoots P → ℝ))
  (Q : Label → StandardIndex F G fam.i fam.ν) (a : Label → normalizerPoints fam.i)
  (onAxis : (fam.relativeSimpleRoots P → ℝ) → (Fin n → ℂ)) (C : ℝ≥0)
  (freq : ∀ l : Label, RealCharacterParameter F (fam.P (Q l)))
  (p : ∀ l : Label, MvPolynomial (fam.relativeSimpleRoots (Q l)) ℂ) (β : Label → ℂ)
  (representative : ℕ → (Fin n → ℂ) → ℂ)

local notation "X" => (fam.relativeSimpleRoots P → ℝ)

/-- If the tested limit is zero and has the specified identity-Weyl Fourier evaluation,
its spatial exponential polynomial vanishes at every coroot coordinate. -/
def WeylIdentitySpatialVanishingStatement : Prop :=
  0 < C →
  fam.HasIdentityFourierEvaluation P spectral Q a onAxis C freq p β representative →
  (∀ f : X → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
    Tendsto (fun k : ℕ => ∫ y, f y * representative k (onAxis y) ∂spectral) atTop (𝓝 0)) →
  ∀ x : X, fam.identityWeylSpatialSum P Q a freq p β x = 0

theorem weylIdentitySpatialVanishing :
    fam.WeylIdentitySpatialVanishingStatement P spectral Q a onAxis C freq p β representative := by
  intro hC hFourier hZero x
  obtain ⟨S, D, hLocal, hTest, hPhase⟩ := hFourier
  let r : ℝ := 1 + ∑ y ∈ S, ‖y‖
  have hr : 0 < r := by
    dsimp [r]
    positivity
  let cutoff : ContDiffBump (0 : X) := ⟨r, r + 1, hr, lt_add_of_pos_right _ one_pos⟩
  let f : X → ℂ := fun y => cutoff y • coordinateFourierPhase x y
  have hf : ContDiff ℝ ∞ f := cutoff.contDiff.smul (contDiff_coordinateFourierPhase x)
  have hfs : HasCompactSupport f := cutoff.hasCompactSupport.smul_right
  have hGerms (y : X) (hy : y ∈ S) : f =ᶠ[𝓝 y] coordinateFourierPhase x := by
    have hball : y ∈ Metric.ball (0 : X) cutoff.rIn := by
      change dist y 0 < r
      rw [dist_zero_right]
      exact (Finset.single_le_sum (fun z _ => norm_nonneg z) hy).trans_lt (lt_one_add _)
    filter_upwards [cutoff.eventuallyEq_one_of_mem_ball hball] with z hz
    change cutoff z = 1 at hz
    simp only [f, hz, one_smul]
  have hlim := tendsto_nhds_unique (hTest f hf hfs).2 (hZero f hf hfs)
  have hCne : ((C : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hC)
  rw [← hPhase x, ← hLocal f _ hGerms]
  exact (mul_eq_zero.mp hlim).resolve_left hCne

attribute [local instance] isClosedImmersion_p

variable [NumberField F]

/-- A positive multiple of the normalized slice pairing that agrees with the vanishing
spatial polynomial gives a zero slice integral. The supplied integrability is retained. -/
theorem relativeSlicePairing_eq_zero_of_identityWeylSpatialSum
    {K : Subgroup (AdelicGroupPoints F G)} (hKc : IsCompact (K : Set (AdelicGroupPoints F G)))
    {φ ψ : AdelicGroupPoints F G → ℂ} {vol : ℝ} (hvol : 0 < vol)
    (hZero : ∀ x : X, fam.identityWeylSpatialSum P Q a freq p β x = 0)
    (x : fam.positiveSplitComponent P) (c : X)
    (hInt : Integrable (fam.squareIntegrablePairingIntegrand K P x.val φ ψ)
      (fam.squareIntegrablePairingMeasure K hKc P))
    (hPair : fam.identityWeylSpatialSum P Q a freq p β c =
      (vol : ℂ) * fam.normalizedPairing K hKc P x.val φ ψ) :
    Integrable (fam.squareIntegrablePairingIntegrand K P x.val φ ψ)
      (fam.squareIntegrablePairingMeasure K hKc P) ∧
    (∫ z, fam.squareIntegrablePairingIntegrand K P x.val φ ψ z
      ∂(fam.squareIntegrablePairingMeasure K hKc P)) = 0 := by
  refine ⟨hInt, ?_⟩
  have hvolne : (vol : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hvol)
  have hnormalized := (mul_eq_zero.mp (hPair.symm.trans (hZero c))).resolve_left hvolne
  have hhalf : fam.halfModulus P x.val ≠ 0 := Complex.exp_ne_zero _
  exact (mul_eq_zero.mp hnormalized).resolve_left (inv_ne_zero (pow_ne_zero _ hhalf))

end Langlands.Global.StandardParabolicFamily
