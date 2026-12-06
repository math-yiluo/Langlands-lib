import Langlands.Group.GL.LeviCentralQuotientMeasure
import Langlands.Representation.Archimedean.UnitaryIndexTwoIntertwiner
import Langlands.Shimura.PEL.HarrisKottwitzCentralizerHaar
import Langlands.Shimura.PEL.HarrisNormOneCoefficientNormalization

/-! # Mixed diagonal coefficient pairings on the Harris norm-one group -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure Filter
open scoped InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace Langlands.Shimura.KottwitzReal

open Langlands.Archimedean

section CoefficientMaps

variable {J H W : Type*} [Group J] [MeasurableSpace J] [MeasurableMul J]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  (μ : Measure J) [IsMulLeftInvariant μ]

local notation "L₂" => Lp ℂ 2 μ

private theorem adjoint_comp_coefficient_intertwines
    (π : J →* (H →L[ℂ] H)) (ρ : J →* (W →L[ℂ] W))
    (hπ : ∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (T : H →L[ℂ] L₂) (U : W →L[ℂ] L₂)
    (hT : ∀ g x, T (π g x) = Lp.compMeasurePreserving _ (measurePreserving_mul_left μ g⁻¹) (T x))
    (hU : ∀ g x, U (ρ g x) = Lp.compMeasurePreserving _ (measurePreserving_mul_left μ g⁻¹) (U x))
    (g : J) (x : W) : T.adjoint (U (ρ g x)) = π g (T.adjoint (U x)) := by
  apply ext_inner_right ℂ
  intro y
  have hy : π g (π g⁻¹ y) = y := by rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel,
    map_one, one_apply_eq_self]
  calc
    ⟪T.adjoint (U (ρ g x)), y⟫_ℂ = ⟪U (ρ g x), T (π g (π g⁻¹ y))⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_left, hy]
    _ = ⟪U x, T (π g⁻¹ y)⟫_ℂ := by
      rw [hU, hT]
      let L : L₂ →ₗᵢ[ℂ] L₂ :=
        Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_mul_left μ g⁻¹)
      exact L.inner_map_map _ _
    _ = ⟪π g (T.adjoint (U x)), y⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← hπ g (T.adjoint (U x)), hy]

end CoefficientMaps

private theorem inner_eq_integral_of_ae {J : Type*} [MeasurableSpace J] {μ : Measure J}
    {a b : J → ℂ} {f k : Lp ℂ 2 μ} (hf : (f : J → ℂ) =ᵐ[μ] a) (hk : (k : J → ℂ) =ᵐ[μ] b) :
    Integrable (fun g => ⟪a g, b g⟫_ℂ) μ ∧ (∫ g, ⟪a g, b g⟫_ℂ ∂μ) = ⟪f, k⟫_ℂ := by
  have h : (fun g => ⟪f g, k g⟫_ℂ) =ᵐ[μ] fun g => ⟪a g, b g⟫_ℂ := by
    filter_upwards [hf, hk] with g hfg hkg
    rw [hfg, hkg]
  exact ⟨(integrable_congr h).mp (L2.integrable_inner f k),
    (integral_congr_ae h).symm.trans (L2.inner_def f k).symm⟩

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

private theorem unitary_inverse_inner {P : RealRepresentation.{u,v,w,h} D C}
    (hP : P.IsUnitaryOnNormOne) (g : G₁) (x y : P.Space) :
    ⟪x, P.action g.val⁻¹ y⟫_ℂ = ⟪P.action g.val x, y⟫_ℂ := by
  rw [← hP g x (P.action g.val⁻¹ y)]
  congr 1
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

/-- The diagonal inverse coefficient, normalized by its Hilbert pairing, pairs with the
forward diagonals of its own discrete series as a rank-one projection. Its products with
forward diagonals of an inequivalent discrete series of the same central character are
integrable and have zero integral. -/
def HarrisNormOneDiscreteSeriesOrthogonalityStatement : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁) [IsHaarMeasure μ],
  ∀ (P : RealRepresentation.{u,v,w,h} D C) (v : P.finitePart.toSubmodule) (d : ℝ),
    P.IsDiscreteSeries μ → HasCentralCharacter σ P.linearAction χ →
    let a (x : P.Space) (g : G₁) := ⟪(v : P.Space), P.action g.val⁻¹ x⟫_ℂ
    ‖(v : P.Space)‖ = 1 →
    (∀ x y : P.Space, (d : ℂ) * (∫ g, ⟪a x g, a y g⟫_ℂ ∂μ) = ⟪x, y⟫_ℂ) →
    (∀ x : P.finitePart.toSubmodule,
      let f (g : G₁) := a v g * ⟪(x : P.Space), P.action g.val (x : P.Space)⟫_ℂ
      Integrable f μ ∧ (d : ℂ) * (∫ g, f g ∂μ) = (‖⟪(v : P.Space), (x : P.Space)⟫_ℂ‖ ^ 2 : ℝ)) ∧
    ∀ Q : RealRepresentation.{u,v,w,h} D C,
      Q.IsDiscreteSeries μ → HasCentralCharacter σ Q.linearAction χ → ¬ Q.IsEquivalent P →
      ∀ x : Q.finitePart.toSubmodule,
        let f (g : G₁) := a v g * ⟪(x : Q.Space), Q.action g.val (x : Q.Space)⟫_ℂ
        Integrable f μ ∧ (∫ g, f g ∂μ) = 0

theorem harrisNormOneDiscreteSeriesOrthogonality :
    HarrisNormOneDiscreteSeriesOrthogonalityStatement.{u,v,w,h} D C := by
  intro χ μ hμ P v d hP hχ a hv hpair
  let : IsHaarMeasure μ := hμ
  let : Module.Finite ℚ A := D.finite_rat
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : T2Space G₁ := t2Space_normOne σ
  let : IsMulRightInvariant μ := isMulRightInvariant_normOne D C μ
  let : IsInvInvariant μ := Langlands.isInvInvariant_of_isMulRightInvariant μ
  let π := P.action.comp (normOne σ).subtype
  have hπ : ∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ := hP.1
  have hiπ := P.isTopologicallyIrreducible_normOne hχ
  obtain ⟨T, hT, hTtrans⟩ := P.exists_normOneInverseCoefficientMap D C μ hχ hP v
  have hscale (x y : P.Space) : (d : ℂ) * ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ := by
    rw [← (inner_eq_integral_of_ae (hT x) (hT y)).2]
    exact hpair x y
  have hproduct (Q : RealRepresentation.{u,v,w,h} D C) (hQ : Q.IsUnitaryOnNormOne)
      (x : Q.Space) (U : Q.Space →L[ℂ] Lp ℂ 2 μ)
      (hU : (U x : G₁ → ℂ) =ᵐ[μ] fun g => ⟪x, Q.action g.val⁻¹ x⟫_ℂ) :
      let f (g : G₁) := a v g * ⟪x, Q.action g.val x⟫_ℂ
      Integrable f μ ∧ (∫ g, f g ∂μ) = ⟪U x, T v⟫_ℂ := by
    have hb (g : G₁) : ⟪⟪x, Q.action g.val⁻¹ x⟫_ℂ, a v g⟫_ℂ =
        a v g * ⟪x, Q.action g.val x⟫_ℂ := by
      rw [RCLike.inner_apply, unitary_inverse_inner D C hQ, inner_conj_symm]
    have hTv : (T (v : P.Space) : G₁ → ℂ) =ᵐ[μ] a v := hT v
    simpa only [hb] using inner_eq_integral_of_ae hU hTv
  constructor
  · intro x
    obtain ⟨U, hU, hUtrans⟩ := P.exists_normOneInverseCoefficientMap D C μ hχ hP x
    have hcomm (g : G₁) : Commute (T.adjoint.comp U) (π g) :=
      ContinuousLinearMap.ext (adjoint_comp_coefficient_intertwines μ π π hπ T U hTtrans hUtrans g)
    obtain ⟨c, hc⟩ := exists_eq_scalar_of_unitary_commute π hπ hiπ _ hcomm
    have hmix (z y : P.Space) : ⟪U z, T y⟫_ℂ = starRingEnd ℂ c * ⟪z, y⟫_ℂ := by
      have he : T.adjoint (U z) = c • z := congrArg (fun S : P.Space →L[ℂ] P.Space => S z) hc
      rw [← ContinuousLinearMap.adjoint_inner_left, he, inner_smul_left]
    have heval : ⟪U v, T v⟫_ℂ = ⟪T v, T x⟫_ℂ := by
      rw [← (inner_eq_integral_of_ae (hU v) (hT v)).2,
        ← (inner_eq_integral_of_ae (hT v) (hT x)).2,
        ← integral_inv_eq_self (fun g => ⟪a v g, a x g⟫_ℂ) μ]
      apply integral_congr_ae (Eventually.of_forall fun g => ?_)
      change ⟪⟪(x : P.Space), P.action g.val⁻¹ (v : P.Space)⟫_ℂ, a v g⟫_ℂ =
        ⟪a v g⁻¹, a x g⁻¹⟫_ℂ
      have hflip (y : P.Space) :
          a y g⁻¹ = starRingEnd ℂ ⟪y, P.action g.val⁻¹ (v : P.Space)⟫_ℂ := by
        change ⟪(v : P.Space), P.action (g⁻¹).val⁻¹ y⟫_ℂ = _
        rw [show (g⁻¹).val⁻¹ = g.val from inv_inv _, inner_conj_symm]
        simpa only [Subgroup.coe_inv, inv_inv] using
          unitary_inverse_inner D C hP.1 g⁻¹ (v : P.Space) y
      rw [RCLike.inner_apply, RCLike.inner_apply, hflip x, hflip v]
      rw [starRingEnd_self_apply]
      exact mul_comm _ _
    have hc' : (d : ℂ) * starRingEnd ℂ c = ⟪(v : P.Space), (x : P.Space)⟫_ℂ := by
      have hOne : ⟪(v : P.Space), (v : P.Space)⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hv]
        norm_num
      have he : (d : ℂ) * ⟪U v, T v⟫_ℂ = ⟪(v : P.Space), (x : P.Space)⟫_ℂ :=
        congrArg ((d : ℂ) * ·) heval |>.trans (hscale v x)
      simpa only [hmix, hOne, mul_one] using he
    obtain ⟨hi, hI⟩ := hproduct P hP.1 x U (hU x)
    refine ⟨hi, ?_⟩
    change (d : ℂ) * (∫ g, a v g * ⟪(x : P.Space), P.action g.val (x : P.Space)⟫_ℂ ∂μ) = _
    have hrev : ⟪(x : P.Space), (v : P.Space)⟫_ℂ =
        starRingEnd ℂ ⟪(v : P.Space), (x : P.Space)⟫_ℂ := (inner_conj_symm _ _).symm
    rw [hI, hmix, ← mul_assoc, hc', hrev, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · intro Q hQ hχQ hne x
    let ρ := Q.action.comp (normOne σ).subtype
    have hρ : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ := hQ.1
    have hiρ := Q.isTopologicallyIrreducible_normOne hχQ
    obtain ⟨U, hU, hUtrans⟩ := Q.exists_normOneInverseCoefficientMap D C μ hχQ hQ x
    have hzero : T.adjoint.comp U = 0 := by
      by_contra hn
      exact hne ((Q.isEquivalent_iff_on_normOne hχQ hχ).mpr
        (exists_equivalence_of_nonzero_unitary_intertwiner ρ π hρ hπ hiρ hiπ _ hn
          (adjoint_comp_coefficient_intertwines μ π ρ hπ T U hTtrans hUtrans)))
    have h := hproduct Q hQ.1 x U (hU x)
    refine ⟨h.1, h.2.trans ?_⟩
    have hz : T.adjoint (U x) = 0 := LinearMap.congr_fun
      (congrArg ContinuousLinearMap.toLinearMap hzero) x
    rw [← ContinuousLinearMap.adjoint_inner_left, hz, inner_zero_left]

end Langlands.Shimura.KottwitzReal
