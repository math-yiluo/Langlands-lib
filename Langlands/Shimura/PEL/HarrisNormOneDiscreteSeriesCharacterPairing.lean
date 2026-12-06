import Langlands.Shimura.PEL.HarrisKottwitzRepresentationEquivalence
import Langlands.Shimura.PEL.HarrisNormOneDiscreteSeriesOrthogonality
import Langlands.Shimura.PEL.HarrisNormOneLeftFiniteCharacterPairing
import Langlands.Shimura.PEL.HarrisNormOneSmoothFiniteVector

/-! # Character pairings of normalized discrete-series coefficients -/

noncomputable section

open Algebra Filter NumberField MeasureTheory MeasureTheory.Measure Set
open Langlands.FiniteVectors Langlands.FunctionAction
open scoped Classical InnerProductSpace TensorProduct Topology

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

private theorem exists_cutoffTest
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

private theorem cutoff_normalized_left (j : ℕ) (k : K∞) (g : G) :
    harrisNormOneLeftInvariantCutoff D C j (normalized σ (k.val⁻¹ * g)) =
      harrisNormOneLeftInvariantCutoff D C j (normalized σ g) := by
  let p : G →* G₁ := (MonoidHom.snd _ _).comp (splitCentreEquiv σ).symm.toMonoidHom
  change harrisNormOneLeftInvariantCutoff D C j (p (k.val⁻¹ * g)) =
    harrisNormOneLeftInvariantCutoff D C j (p g)
  rw [map_mul]
  exact harrisNormOneLeftInvariantCutoff_left_mul D C j k.val⁻¹ (K∞.inv_mem k.property) (p g)

/-- The reduction of an absolutely integrable character pairing to finitely many diagonal
coefficient pairings, with the finite-dimensional subspace of compact-finite vectors chosen
to contain a prescribed finite-dimensional subspace of compact-finite vectors. -/
def HarrisNormOneLeftFiniteCharacterPairingContainingStatement : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁) [IsHaarMeasure μ],
  ∀ (P : RealRepresentation.{u,v,w,h} D C) (Θ : G → ℂ),
    HasCentralCharacter σ P.linearAction χ⁻¹ → P.IsRegularCharacterFunction μ χ Θ →
  ∀ N : Submodule ℂ P.Space, FiniteDimensional ℂ N → N ≤ P.finitePart.toSubmodule →
  ∀ b : G → ℂ, Continuous b → IsLeftCompactFinite D C b →
    IsSmoothOnNormOne σ (fun g => b g.val) →
    (∀ (r : positiveRealScalars) (g : G),
      b (scalarPoint σ r.val * g) = (χ (scalarCentral σ r.val) : ℂ) * b g) →
    Integrable (fun g : G₁ => b g.val * Θ g.val) μ →
    (∀ x : P.finitePart.toSubmodule,
      Integrable (fun g : G₁ => b g.val * ⟪(x : P.Space), P.action g.val (x : P.Space)⟫_ℂ) μ) →
    ∃ (M : Submodule ℂ P.Space) (m : ℕ) (e : OrthonormalBasis (Fin m) ℂ M),
      N ≤ M ∧ M ≤ P.finitePart.toSubmodule ∧
      (∫ g : G₁, b g.val * Θ g.val ∂μ) =
        ∑ i, ∫ g : G₁, b g.val * ⟪(e i : P.Space), P.action g.val (e i : P.Space)⟫_ℂ ∂μ

theorem harrisNormOneLeftFiniteCharacterPairingContaining :
    HarrisNormOneLeftFiniteCharacterPairingContainingStatement.{u,v,w,h} D C := by
  intro χ μ hμ P Θ hχ hΘ N hN hNF b hb hbfin hbsmooth hbcov hΘint hdiag
  let : IsHaarMeasure μ := hμ
  let : Module.Finite ℚ A := D.finite_rat
  let : FiniteDimensional ℂ N := hN
  have hchar : Continuous fun r : ℝˣ => (χ (scalarCentral σ r) : ℂ) :=
    Units.continuous_val.comp ((P.continuous_centralCharacter D C hχ).comp
      ((continuous_scalarPoint σ).subtype_mk _))
  choose f hcut₁ hcut using exists_cutoffTest D C χ hchar b hbsmooth hbcov
  let η (j : ℕ) (g : G₁) : ℂ := harrisNormOneLeftInvariantCutoff D C j g
  let b₁ (g : G₁) : ℂ := b g.val
  let ηG (j : ℕ) (g : G) : ℂ := η j (normalized σ g)
  obtain ⟨M₀, hM₀, hMF₀, htest⟩ := harrisLeftInvariantCutoffImage D C χ μ P hχ b hb hbfin
  let : FiniteDimensional ℂ M₀ := hM₀
  let M : Submodule ℂ P.Space := M₀ ⊔ N
  have hMF : M ≤ P.finitePart.toSubmodule := sup_le hMF₀ hNF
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
  have himage (j : ℕ) (x : P.Space) : P.integratedTestFunction μ (f j) x ∈ M :=
    Submodule.mem_sup_left (htest (f j) (ηG j)
      (fun k g => congrArg Complex.ofReal (cutoff_normalized_left D C j k g)) (hcut j) x)
  refine ⟨M, Module.finrank ℂ M, e, le_sup_right, hMF, ?_⟩
  exact harrisNormOneCoefficientCutoffPairing D C χ μ P Θ hΘ b₁ η f M _ e 1 hcut₁
    hnorm hlim himage hΘint (fun i => hdiag ⟨(e i : P.Space), hMF (e i).property⟩)

private theorem sum_normSq_inner_eq_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {M : Submodule ℂ H} {m : ℕ} (e : OrthonormalBasis (Fin m) ℂ M)
    {v : H} (hvM : v ∈ M) (hv : ‖v‖ = 1) :
    ∑ i, (((‖⟪v, (e i : H)⟫_ℂ‖ ^ 2 : ℝ)) : ℂ) = 1 := by
  let w : M := ⟨v, hvM⟩
  have hterm (i : Fin m) :
      (((‖⟪v, (e i : H)⟫_ℂ‖ ^ 2 : ℝ)) : ℂ) = ⟪w, e i⟫_ℂ * ⟪e i, w⟫_ℂ := by
    change _ = ⟪v, (e i : H)⟫_ℂ * ⟪(e i : H), v⟫_ℂ
    rw [← inner_conj_symm (e i : H) v, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Finset.sum_congr rfl fun i _ => hterm i, e.sum_inner_mul_inner w w, Submodule.coe_inner,
    inner_self_eq_norm_sq_to_K]
  change ((‖v‖ : ℂ)) ^ 2 = 1
  rw [hv]
  norm_num

/-- The character pairing of a normalized diagonal inverse coefficient of a smooth unit
compact-finite vector in a discrete series. Under absolute integrability of the product with
the character, it is one for representations equivalent to the given discrete series and zero
for inequivalent discrete series of the same central character. -/
def HarrisNormOneDiscreteSeriesCharacterPairingStatement : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁) [IsHaarMeasure μ],
  ∀ (P₀ : RealRepresentation.{u,v,w,h} D C) (v : P₀.finitePart.toSubmodule) (d : ℝ),
    P₀.IsDiscreteSeries μ → HasCentralCharacter σ P₀.linearAction χ⁻¹ →
    ‖(v : P₀.Space)‖ = 1 →
    IsSmoothOnNormOne σ (fun g => ⟪(v : P₀.Space), P₀.action g.val⁻¹ (v : P₀.Space)⟫_ℂ) →
    let a (x : P₀.Space) (g : G₁) := ⟪(v : P₀.Space), P₀.action g.val⁻¹ x⟫_ℂ
    (∀ x y : P₀.Space, (d : ℂ) * (∫ g, ⟪a x g, a y g⟫_ℂ ∂μ) = ⟪x, y⟫_ℂ) →
  ∀ (P : RealRepresentation.{u,v,w,h} D C) (Θ : G → ℂ),
    P.IsDiscreteSeries μ → HasCentralCharacter σ P.linearAction χ⁻¹ →
    P.IsRegularCharacterFunction μ χ Θ →
    Integrable (fun g : G₁ => (d : ℂ) * a v g * Θ g.val) μ →
    (∫ g : G₁, (d : ℂ) * a v g * Θ g.val ∂μ) = if P.IsEquivalent P₀ then 1 else 0

theorem harrisNormOneDiscreteSeriesCharacterPairing :
    HarrisNormOneDiscreteSeriesCharacterPairingStatement.{u,v,w,h} D C := by
  intro χ μ hμ P₀ v d hP₀ hχ₀ hv hsmooth a hpair P Θ hP hχ hΘ hint
  let : IsHaarMeasure μ := hμ
  let : Module.Finite ℚ A := D.finite_rat
  obtain ⟨horth, hinequiv⟩ :=
    harrisNormOneDiscreteSeriesOrthogonality D C χ⁻¹ μ P₀ v d hP₀ hχ₀ hv hpair
  let bG : G → ℂ := fun g => (d : ℂ) * ⟪(v : P₀.Space), P₀.action g⁻¹ (v : P₀.Space)⟫_ℂ
  have hb : Continuous bG := continuous_const.mul (continuous_const.inner
    (P₀.continuous_action.comp (continuous_inv.prodMk continuous_const)))
  have hbfin : IsLeftCompactFinite D C bG :=
    RealRepresentation.isLeftCompactFinite_inverseCoefficient D C P₀ v v (d : ℂ)
  have hbsmooth : IsSmoothOnNormOne σ (fun g => bG g.val) := by
    intro k c g₀
    obtain ⟨Ω, F, hΩ, h₀, hF, hEq⟩ := hsmooth k c g₀
    exact ⟨Ω, fun y => (d : ℂ) * F y, hΩ, h₀, contDiffOn_const.mul hF,
      fun g hg => congrArg ((d : ℂ) * ·) (hEq g hg)⟩
  have hbcov (r : positiveRealScalars) (g : G) :
      bG (scalarPoint σ r.val * g) = (χ (scalarCentral σ r.val) : ℂ) * bG g := by
    let z := scalarCentral σ r.val
    have hz : P₀.action (z⁻¹ : Subgroup.center G).val (v : P₀.Space) =
        (χ z : ℂ) • (v : P₀.Space) := by
      have hχz : ((χ⁻¹) z⁻¹ : ℂˣ) = χ z := by
        change (χ z⁻¹)⁻¹ = χ z
        rw [map_inv, inv_inv]
      have := hχ₀ z⁻¹ (v : P₀.Space)
      rw [hχz] at this
      exact this
    change (d : ℂ) * ⟪(v : P₀.Space), P₀.action (z.val * g)⁻¹ (v : P₀.Space)⟫_ℂ =
      (χ z : ℂ) * ((d : ℂ) * ⟪(v : P₀.Space), P₀.action g⁻¹ (v : P₀.Space)⟫_ℂ)
    rw [mul_inv_rev, map_mul, mul_apply_eq_comp,
      show (z.val)⁻¹ = (z⁻¹ : Subgroup.center G).val from rfl, hz, map_smul, inner_smul_right]
    ring
  have hfactor (Q : RealRepresentation.{u,v,w,h} D C) (x : Q.Space) :
      (fun g : G₁ => bG g.val * ⟪x, Q.action g.val x⟫_ℂ) =
        fun g => (d : ℂ) * (a v g * ⟪x, Q.action g.val x⟫_ℂ) :=
    funext fun g => mul_assoc _ _ _
  split_ifs with hequiv
  · have hΘ₀ : P₀.IsRegularCharacterFunction μ χ Θ :=
      ⟨hΘ.1, hΘ.2.1, fun f => ⟨(hΘ.2.2 f).1,
        (hequiv.hasTrace_iff μ f.toFun _).mp (hΘ.2.2 f).2⟩⟩
    have hdiag (x : P₀.finitePart.toSubmodule) :
        Integrable (fun g : G₁ =>
          bG g.val * ⟪(x : P₀.Space), P₀.action g.val (x : P₀.Space)⟫_ℂ) μ := by
      rw [hfactor]
      exact (horth x).1.const_mul _
    have hterm (x : P₀.finitePart.toSubmodule) :
        (∫ g : G₁, bG g.val * ⟪(x : P₀.Space), P₀.action g.val (x : P₀.Space)⟫_ℂ ∂μ) =
          (((‖⟪(v : P₀.Space), (x : P₀.Space)⟫_ℂ‖ ^ 2 : ℝ)) : ℂ) := by
      rw [hfactor, integral_const_mul]
      exact (horth x).2
    let N : Submodule ℂ P₀.Space := ℂ ∙ (v : P₀.Space)
    have hNF : N ≤ P₀.finitePart.toSubmodule :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr v.property
    obtain ⟨M, m, e, hNM, hMF, hsum⟩ :=
      harrisNormOneLeftFiniteCharacterPairingContaining D C χ μ P₀ Θ hχ₀ hΘ₀ N
        inferInstance hNF bG hb hbfin hbsmooth hbcov hint hdiag
    have hvM : (v : P₀.Space) ∈ M := hNM (Submodule.mem_span_singleton_self _)
    change (∫ g : G₁, bG g.val * Θ g.val ∂μ) = 1
    rw [hsum, Finset.sum_congr rfl fun i _ => hterm ⟨(e i : P₀.Space), hMF (e i).property⟩]
    exact sum_normSq_inner_eq_one e hvM hv
  · have hdiag (x : P.finitePart.toSubmodule) :
        Integrable (fun g : G₁ =>
          bG g.val * ⟪(x : P.Space), P.action g.val (x : P.Space)⟫_ℂ) μ := by
      rw [hfactor]
      exact (hinequiv P hP hχ hequiv x).1.const_mul _
    obtain ⟨M, m, e, hMF, hsum⟩ :=
      harrisNormOneLeftFiniteCharacterPairing D C χ μ P Θ hχ hΘ bG hb hbfin hbsmooth hbcov
        hint hdiag
    change (∫ g : G₁, bG g.val * Θ g.val ∂μ) = 0
    rw [hsum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hfactor, integral_const_mul,
      (hinequiv P hP hχ hequiv ⟨(e i : P.Space), hMF (e i).property⟩).2, mul_zero]

/-- Every discrete series with a central character has a normalized diagonal inverse
coefficient of a unit compact-finite vector, smooth on the norm-one group, whose absolutely
integrable character pairings with discrete series of the same central character are one on
the equivalence class and zero off it. -/
def HarrisNormOneDiscreteSeriesCoefficientCharacterPairingStatement : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁) [IsHaarMeasure μ],
  ∀ P₀ : RealRepresentation.{u,v,w,h} D C,
    P₀.IsDiscreteSeries μ → HasCentralCharacter σ P₀.linearAction χ⁻¹ →
    ∃ (x : P₀.finitePart.toSubmodule) (d : ℝ), ‖(x : P₀.Space)‖ = 1 ∧ 0 < d ∧
      let b : G₁ → ℂ :=
        fun g => (d : ℂ) * ⟪(x : P₀.Space), P₀.action g.val⁻¹ (x : P₀.Space)⟫_ℂ
      IsSmoothOnNormOne σ b ∧
      ∀ (P : RealRepresentation.{u,v,w,h} D C) (Θ : G → ℂ),
        P.IsDiscreteSeries μ → HasCentralCharacter σ P.linearAction χ⁻¹ →
        P.IsRegularCharacterFunction μ χ Θ →
        Integrable (fun g : G₁ => b g * Θ g.val) μ →
        (∫ g : G₁, b g * Θ g.val ∂μ) = if P.IsEquivalent P₀ then 1 else 0

theorem harrisNormOneDiscreteSeriesCoefficientCharacterPairing :
    HarrisNormOneDiscreteSeriesCoefficientCharacterPairingStatement.{u,v,w,h} D C := by
  intro χ μ hμ P₀ hP₀ hχ₀
  let : IsHaarMeasure μ := hμ
  obtain ⟨x, hx, hsmooth⟩ := harrisNormOneSmoothFiniteVector D C μ P₀ χ⁻¹ hP₀.1 hχ₀
  obtain ⟨d, hd, _, hpair⟩ :=
    harrisNormOneUnitVectorCoefficientNormalization D C χ μ hμ P₀ hP₀ hχ₀ x hx
  refine ⟨x, d, hx, hd, ?_, ?_⟩
  · intro k c g₀
    obtain ⟨Ω, F, hΩ, h₀, hF, hEq⟩ := hsmooth (x : P₀.Space) k c g₀
    exact ⟨Ω, fun y => (d : ℂ) * F y, hΩ, h₀, contDiffOn_const.mul hF,
      fun g hg => congrArg ((d : ℂ) * ·) (hEq g hg)⟩
  · exact harrisNormOneDiscreteSeriesCharacterPairing D C χ μ P₀ x d hP₀ hχ₀ hx
      (hsmooth (x : P₀.Space)) (fun y z => (hpair y z).2)

end Langlands.Shimura.KottwitzReal
