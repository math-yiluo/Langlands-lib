import Langlands.Shimura.PEL.HarrisKottwitzFiniteTrace
import Langlands.Shimura.PEL.HarrisLeftFiniteCentralAverage
import Langlands.Shimura.PEL.HarrisNormOneCoefficientCutoffPairing
import Langlands.Shimura.PEL.HarrisNormOneLeftInvariantCutoffs

/-! # Character pairings of smooth left-finite coefficients -/

noncomputable section

open Algebra Filter NumberField MeasureTheory MeasureTheory.Measure Set
open Langlands.FiniteVectors Langlands.FunctionAction
open scoped InnerProductSpace TensorProduct Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "K∞" => D.archimedeanCentralizer C
local notation "Λ" => functionRepresentation K∞ G

/-- The inverse coefficient is left `K_∞`-finite when its second vector is `K_∞`-finite. -/
theorem RealRepresentation.isLeftCompactFinite_inverseCoefficient
    (P : RealRepresentation.{u,v,w,h} D C) (v : P.Space) (x : P.finitePart.toSubmodule) (d : ℂ) :
    IsLeftCompactFinite D C (fun g : G => d * ⟪v, P.action g⁻¹ (x : P.Space)⟫_ℂ) := by
  let T : Representation.IntertwiningMap
      (P.linearAction.comp (Subgroup.subtype K∞)) Λ :=
    { toLinearMap :=
        { toFun := fun y g => d * ⟪v, P.action g⁻¹ y⟫_ℂ
          map_add' := fun y z => funext fun g => by simp [mul_add]
          map_smul' := fun c y => funext fun g => by
            simp only [map_smul, inner_smul_right, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              mul_left_comm d c] }
      isIntertwining' := fun k => LinearMap.ext fun y => funext fun g => by
        change d * ⟪v, P.action g⁻¹ (P.action k.val y)⟫_ℂ =
          d * ⟪v, P.action (k.val⁻¹ * g)⁻¹ y⟫_ℂ
        rw [mul_inv_rev, inv_inv, map_mul, mul_apply_eq_comp] }
  change IsFiniteVector Λ (T (x : P.Space))
  exact IsFiniteVector.map T x.property

private theorem exists_leftInvariantCutoffTest
    (χ : Subgroup.center G →* ℂˣ)
    (hchar : Continuous fun r : ℝˣ => (χ (scalarCentral σ r) : ℂ))
    (b : G → ℂ) (hbsmooth : IsSmoothOnNormOne σ (fun g => b g.val))
    (hbcov : ∀ (r : positiveRealScalars) (g : G),
      b (scalarPoint σ r.val * g) = (χ (scalarCentral σ r.val) : ℂ) * b g)
    (j : ℕ) :
    ∃ f : TestFunction σ χ,
      (∀ g : G₁, f.toFun g.val = (harrisNormOneLeftInvariantCutoff D C j g : ℂ) * b g.val) ∧
      ∀ g : G, f.toFun g =
        (harrisNormOneLeftInvariantCutoff D C j (normalized σ g) : ℂ) * b g := by
  let : Module.Finite ℚ A := D.finite_rat
  let : Nontrivial (ℝ ⊗[ℚ] A) := nontrivial_realTensor D
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_ne_zero ℝ
    (one_ne_zero : (1 : ℝ ⊗[ℚ] A) ≠ 0)
  let L : (ℝ ⊗[ℚ] A) →ₗ[ℝ] ℝ := (ℓ 1)⁻¹ • ℓ
  have hL : L 1 = 1 := inv_mul_cancel₀ hℓ
  let η (g : G₁) : ℂ := harrisNormOneLeftInvariantCutoff D C j g
  let b₁ (g : G₁) : ℂ := b g.val
  have hsmooth : IsSmoothOnNormOne σ (fun g => η g * b₁ g) := by
    intro d c g₀
    obtain ⟨U, F, hU, h₀, hF, hη⟩ := harrisNormOneLeftInvariantCutoff_smooth D C j d c g₀
    obtain ⟨V, H, hV, h₀', hH, hb₁⟩ := hbsmooth d c g₀
    exact ⟨U ∩ V, fun y => F y * H y, hU.inter hV, ⟨h₀, h₀'⟩,
      (hF.mono inter_subset_left).mul (hH.mono inter_subset_right),
      fun g hg => congrArg₂ (· * ·) (hη g hg.1) (hb₁ g hg.2)⟩
  have hηcompact : HasCompactSupport η :=
    (harrisNormOneLeftInvariantCutoff_hasCompactSupport D C j).comp_left Complex.ofReal_zero
  have hcompact : HasCompactSupport (fun g => η g * b₁ g) :=
    hηcompact.mul_right (f' := b₁)
  let f := TestFunction.ofNormOne σ L hL χ hchar (fun g => η g * b₁ g) hsmooth hcompact
  refine ⟨f, ?_, ?_⟩
  · intro g
    exact TestFunction.ofNormOne_apply σ L hL χ hchar _ hsmooth hcompact g
  · intro g
    let r : positiveRealScalars := ⟨scale σ g, scale_mem_positiveRealScalars σ g⟩
    have he := hbcov r (normalized σ g).val
    change b (scalarPoint σ (scale σ g) * (normalized σ g).val) =
      (χ (scalarCentral σ (scale σ g)) : ℂ) * b (normalized σ g).val at he
    rw [scalarPoint_mul_normalized] at he
    change (χ (scalarCentral σ (scale σ g)) : ℂ) *
      (η (normalized σ g) * b (normalized σ g).val) = η (normalized σ g) * b g
    rw [he, mul_left_comm]

private theorem leftInvariantCutoff_normalized (j : ℕ) (k : K∞) (g : G) :
    harrisNormOneLeftInvariantCutoff D C j (normalized σ (k.val⁻¹ * g)) =
      harrisNormOneLeftInvariantCutoff D C j (normalized σ g) := by
  let p : G →* G₁ := (MonoidHom.snd _ _).comp (splitCentreEquiv σ).symm.toMonoidHom
  change harrisNormOneLeftInvariantCutoff D C j (p (k.val⁻¹ * g)) =
    harrisNormOneLeftInvariantCutoff D C j (p g)
  rw [map_mul]
  exact harrisNormOneLeftInvariantCutoff_left_mul D C j k.val⁻¹ (K∞.inv_mem k.property) (p g)

/-- An absolutely integrable character pairing with a smooth, continuous, left-finite
function of split-centre character `χ` reduces to a finite sum of pairings with diagonal
coefficients of compact-finite vectors. -/
def HarrisNormOneLeftFiniteCharacterPairingStatement : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁) [IsHaarMeasure μ],
  ∀ (P : RealRepresentation.{u,v,w,h} D C) (Θ : G → ℂ),
    HasCentralCharacter σ P.linearAction χ⁻¹ → P.IsRegularCharacterFunction μ χ Θ →
  ∀ b : G → ℂ, Continuous b → IsLeftCompactFinite D C b →
    IsSmoothOnNormOne σ (fun g => b g.val) →
    (∀ (r : positiveRealScalars) (g : G),
      b (scalarPoint σ r.val * g) = (χ (scalarCentral σ r.val) : ℂ) * b g) →
    Integrable (fun g : G₁ => b g.val * Θ g.val) μ →
    (∀ x : P.finitePart.toSubmodule,
      Integrable (fun g : G₁ => b g.val * ⟪(x : P.Space), P.action g.val (x : P.Space)⟫_ℂ) μ) →
    ∃ (M : Submodule ℂ P.Space) (m : ℕ) (e : OrthonormalBasis (Fin m) ℂ M),
      M ≤ P.finitePart.toSubmodule ∧
      (∫ g : G₁, b g.val * Θ g.val ∂μ) =
        ∑ i, ∫ g : G₁, b g.val * ⟪(e i : P.Space), P.action g.val (e i : P.Space)⟫_ℂ ∂μ

theorem harrisNormOneLeftFiniteCharacterPairing :
    HarrisNormOneLeftFiniteCharacterPairingStatement.{u,v,w,h} D C := by
  intro χ μ hμ P Θ hχ hΘ b hb hbfin hbsmooth hbcov hΘint hdiag
  let : IsHaarMeasure μ := hμ
  let : Module.Finite ℚ A := D.finite_rat
  have hchar : Continuous fun r : ℝˣ => (χ (scalarCentral σ r) : ℂ) :=
    Units.continuous_val.comp ((P.continuous_centralCharacter D C hχ).comp
      ((continuous_scalarPoint σ).subtype_mk _))
  choose f hcut₁ hcut using exists_leftInvariantCutoffTest D C χ hchar b hbsmooth hbcov
  let η (j : ℕ) (g : G₁) : ℂ := harrisNormOneLeftInvariantCutoff D C j g
  let b₁ (g : G₁) : ℂ := b g.val
  let ηG (j : ℕ) (g : G) : ℂ := η j (normalized σ g)
  obtain ⟨M, hM, hMF, htest⟩ := harrisLeftInvariantCutoffImage D C χ μ P hχ b hb hbfin
  let : FiniteDimensional ℂ M := hM
  let e := stdOrthonormalBasis ℂ M
  have hnorm (j : ℕ) (g : G₁) : ‖η j g‖ ≤ 1 := by
    have hi := harrisNormOneLeftInvariantCutoff_mem_Icc D C j g
    change ‖((harrisNormOneLeftInvariantCutoff D C j g : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hi.1]
    exact hi.2
  have hlim (g : G₁) : Tendsto (fun j => η j g) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [harrisNormOneLeftInvariantCutoff_eventually_eq_one D C g] with j hj
    exact (Complex.ofReal_one.symm.trans (congrArg Complex.ofReal hj).symm)
  refine ⟨M, Module.finrank ℂ M, e, hMF, ?_⟩
  exact harrisNormOneCoefficientCutoffPairing D C χ μ P Θ hΘ b₁ η f M _ e 1 hcut₁
    hnorm hlim (fun j => htest (f j) (ηG j)
      (fun k g => congrArg Complex.ofReal (leftInvariantCutoff_normalized D C j k g)) (hcut j)) hΘint
    (fun i => hdiag ⟨(e i : P.Space), hMF (e i).property⟩)

end Langlands.Shimura.KottwitzReal
