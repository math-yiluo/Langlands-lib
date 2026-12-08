import Langlands.Shimura.PEL.HarrisNormOneWittQuotientHaar
import Langlands.Shimura.PEL.HarrisRealUnipotentHaar

/-! # Unipotent change of variables for Witt orbital integrals -/

noncomputable section

open NumberField MeasureTheory MeasureTheory.Measure Topology Langlands.QuotientIntegration
open Langlands.TraceFormula
open scoped Classical ENNReal NNReal

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

variable {r : ℕ} {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  (D : CentralSimpleUnitaryData E F A (r + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => normOne σ
local notation "P" => harrisRealIsotropicLineStabilizer D C (Nat.succ_pos r)
local notation "P₀" => harrisNormOneParabolic D C
local notation "N₀" => harrisNormOneWittUnipotent D C
local notation "N" => (harrisRealParabolicProjection D C).ker
local notation "M" => harrisRealNormalizedLevi D C
local notation "K" => harrisNormOneCompact D C
local notation "AP" => Multiplicative ℝ
local notation "j" => harrisNormOneWittLeviInclusion D C
local notation "μN" => harrisRealUnipotentHaar D C

/-- Inclusion of the unipotent radical into the signed norm-one group. -/
def harrisNormOneWittUnipotentInclusion : N →* G₁ :=
  (harrisNormOneParabolicInclusion D C).comp
    ((N₀).subtype.comp (harrisNormOneWittUnipotentEquiv D C).symm.toMonoidHom)

local notation "ι" => harrisNormOneWittUnipotentInclusion D C

@[simp]
theorem harrisNormOneWittUnipotentInclusion_val (n : N) : (ι n).val = (n.val : G) := rfl

theorem isClosedEmbedding_harrisNormOneWittUnipotentInclusion : IsClosedEmbedding ι := by
  have hN₀ : IsClosed (N₀ : Set P₀) := by
    change IsClosed {p : P₀ | harrisRealParabolicProjection D C p.val = 1}
    exact isClosed_eq ((continuous_harrisRealParabolicProjection D C).comp continuous_subtype_val)
      continuous_const
  exact (isClosedEmbedding_harrisNormOneParabolicInclusion D C).comp
    (hN₀.isClosedEmbedding_subtypeVal.comp
      (harrisNormOneWittUnipotentEquiv D C).symm.toHomeomorph.isClosedEmbedding)

variable [Module.Finite ℚ A]

private theorem continuous_unipotentConj :
    Continuous (fun x : P × N => harrisRealUnipotentConj D C x.1 x.2) := by
  exact (((continuous_fst.mul (continuous_subtype_val.comp continuous_snd)).mul
    continuous_fst.inv).subtype_mk _)

private theorem continuous_unipotentConj_at (p : P) :
    Continuous (harrisRealUnipotentConj D C p) := by
  have hp : Continuous (fun n : N => (p, n)) := continuous_const.prodMk continuous_id
  exact (continuous_unipotentConj D C).comp hp

private def unipotentConjEquiv (p : P) : N ≃ₜ* N where
  toFun := harrisRealUnipotentConj D C p
  invFun := harrisRealUnipotentConj D C p⁻¹
  left_inv := harrisRealUnipotentConj_inv_apply D C p
  right_inv n := by simpa only [inv_inv] using harrisRealUnipotentConj_inv_apply D C p⁻¹ n
  map_mul' n₁ n₂ := by
    apply Subtype.ext
    change p * (n₁.val * n₂.val) * p⁻¹ = (p * n₁.val * p⁻¹) * (p * n₂.val * p⁻¹)
    group
  continuous_toFun := continuous_unipotentConj_at D C p
  continuous_invFun := continuous_unipotentConj_at D C p⁻¹

private local instance : MeasurableSpace N := borel _
private local instance : BorelSpace N := ⟨rfl⟩

/-- The Lang map Haar multiplier is the same at every parabolic conjugate of
a regular semisimple point. -/
theorem exists_pos_map_harrisRealUnipotentDisplacement_conj
    (p : P) (hp : IsRegularSemisimple D C (p : G)) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ m : P,
      (μN).map (harrisRealUnipotentDisplacement D C (m⁻¹ * p * m)) = c • μN := by
  let : T2Space G₁ := t2Space_normOne σ
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  have hι := isClosedEmbedding_harrisNormOneWittUnipotentInclusion D C
  let : T2Space N := hι.isEmbedding.t2Space
  let : LocallyCompactSpace N := hι.locallyCompactSpace
  let : SecondCountableTopology N := hι.isEmbedding.secondCountableTopology
  let : IsHaarMeasure μN := isHaarMeasure_harrisRealUnipotentHaar D C
  obtain ⟨c, hc, hL⟩ := map_harrisRealUnipotentDisplacement D C p
    (injective_harrisRealUnipotentAd_displacement_of_isRegularSemisimple D C p hp)
  refine ⟨c, hc, fun m => ?_⟩
  let e := unipotentConjEquiv D C m
  let L := harrisRealUnipotentDisplacement D C p
  have he : Measurable (e : N → N) := e.continuous.measurable
  have he' : Measurable (e.symm : N → N) := e.symm.continuous.measurable
  have hLm : Measurable L := (continuous_harrisRealUnipotentDisplacement D C p).measurable
  have hconj :
      harrisRealUnipotentDisplacement D C (m⁻¹ * p * m) = ⇑e.symm ∘ (L ∘ ⇑e) := by
    funext n
    apply Subtype.ext
    change (m⁻¹ * p * m)⁻¹ * n.val⁻¹ * (m⁻¹ * p * m) * n.val =
      m⁻¹ * (p⁻¹ * (m * n.val * m⁻¹)⁻¹ * p * (m * n.val * m⁻¹)) * m
    group
  let d := haarScalarFactor ((μN).map e) μN
  have he_scale : (μN).map e = d • μN :=
    letI : IsHaarMeasure ((μN).map e) := e.isHaarMeasure_map _
    isMulLeftInvariant_eq_smul _ _
  have he'_scale : d • (μN).map e.symm = μN := by
    rw [← Measure.map_smul d he'.aemeasurable, ← he_scale, Measure.map_map he' he]
    simp
  calc
    (μN).map (harrisRealUnipotentDisplacement D C (m⁻¹ * p * m)) =
        (((μN).map e).map L).map e.symm := by
      rw [hconj, ← Measure.map_map he' (hLm.comp he), ← Measure.map_map hLm he]
    _ = d • (c • (μN).map e.symm) := by
      rw [he_scale, Measure.map_smul d hLm.aemeasurable, hL,
        Measure.map_smul d he'.aemeasurable, Measure.map_smul c he'.aemeasurable]
    _ = c • μN := by rw [smul_comm d c, he'_scale]

variable {γ : AlgebraInvolution.Points D.rationalInvolution ℝ}
  (R : HarrisWittLeviRepresentative D C γ)

local notation "δ" => (R.conjugator.val⁻¹ * γ * R.conjugator.val)
local notation "y" => normalized σ δ
local notation "H" => sliceCentralizer D δ
local notation "HM" => harrisNormOneCompactLeviCentralizer D C δ
local notation "ψ" => harrisNormOneIwasawaQuotientMap D C δ
local notation "X" => M × (N × K)

/-- In the unipotent integral, \((m,n,k)\) evaluates the test at
\(k^{-1}(m^{-1}ym)n k\), where \(y\) is the normalized Witt representative. -/
def harrisNormOneWittConstantTermCoordinates (x : X) : G₁ :=
  x.2.2.val⁻¹ * ((j (1, x.1))⁻¹ * y * j (1, x.1) * ι x.2.1) * x.2.2.val

theorem continuous_harrisNormOneWittConstantTermCoordinates :
    Continuous (harrisNormOneWittConstantTermCoordinates D C R) := by
  have hm : Continuous (fun x : X => j (1, x.1)) :=
    (isEmbedding_harrisNormOneWittLeviInclusion D C).continuous.comp
      (continuous_const.prodMk continuous_fst)
  have hn : Continuous (fun x : X => ι x.2.1) :=
    (isClosedEmbedding_harrisNormOneWittUnipotentInclusion D C).continuous.comp
      (continuous_fst.comp continuous_snd)
  have hk : Continuous (fun x : X => x.2.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  exact (hk.inv.mul (((hm.inv.mul continuous_const).mul hm).mul hn)).mul hk

private def wittOrbitalDisplacement (x : X) : X :=
  (x.1, harrisRealUnipotentDisplacement D C (x.1.val⁻¹ * R.point * x.1.val) x.2.1, x.2.2)

private theorem continuous_wittOrbitalDisplacement :
    Continuous (wittOrbitalDisplacement D C R) := by
  have hm : Continuous (fun x : X => x.1.val) := continuous_subtype_val.comp continuous_fst
  have hp : Continuous (fun x : X => x.1.val⁻¹ * R.point * x.1.val) :=
    (hm.inv.mul continuous_const).mul hm
  have hn : Continuous (fun x : X => x.2.1) := continuous_fst.comp continuous_snd
  have hl := ((continuous_unipotentConj D C).comp (hp.inv.prodMk hn.inv)).mul hn
  exact continuous_fst.prodMk (hl.prodMk (continuous_snd.comp continuous_snd))

omit [Module.Finite ℚ A] in
private theorem iwasawa_one_mul (x : X) :
    harrisNormOneIwasawaMul D C (((1, x.1), x.2.1), x.2.2) =
      j (1, x.1) * ι x.2.1 * x.2.2.val := by
  apply Subtype.ext
  change ((harrisNormOneLeviUnipotentProduct D C ((1, x.1), x.2.1)).val : G) * x.2.2.val.val =
    (j (1, x.1)).val * (ι x.2.1).val * x.2.2.val.val
  simp only [harrisNormOneLeviUnipotentProduct_val, harrisNormOneWittLeviInclusion_val,
    harrisNormOneWittUnipotentInclusion_val, Subgroup.coe_mul]

omit [Module.Finite ℚ A] in
private theorem orbitalPoint_wittOrbitalDisplacement (x : X) :
    twistedOrbitFunction (MonoidHom.id G₁) y id (ψ x) =
      harrisNormOneWittConstantTermCoordinates D C R (wittOrbitalDisplacement D C R x) := by
  change (harrisNormOneIwasawaMul D C (((1, x.1), x.2.1), x.2.2))⁻¹ * y *
    harrisNormOneIwasawaMul D C (((1, x.1), x.2.1), x.2.2) =
      harrisNormOneWittConstantTermCoordinates D C R (wittOrbitalDisplacement D C R x)
  rw [iwasawa_one_mul D C x]
  apply Subtype.ext
  let m := x.1.val
  let p := R.point
  let n := x.2.1
  let k := x.2.2.val.val
  have hLval : (ι (harrisRealUnipotentDisplacement D C (m⁻¹ * p * m) n)).val =
      ((m : G)⁻¹ * (p : G) * (m : G))⁻¹ * (n.val : G)⁻¹ *
        ((m : G)⁻¹ * (p : G) * (m : G)) * (n.val : G) := rfl
  have hm : (j (1, x.1)).val = (m : G) := by
    rw [harrisNormOneWittLeviInclusion_val]
    simp [m]
  change ((j (1, x.1)).val * (ι n).val * k)⁻¹ * (y).val * ((j (1, x.1)).val * (ι n).val * k) =
    k⁻¹ * ((j (1, x.1)).val⁻¹ * (y).val * (j (1, x.1)).val *
      (ι (harrisRealUnipotentDisplacement D C (m⁻¹ * p * m) n)).val) * k
  rw [hLval, hm, ← R.point_eq, harrisNormOneWittUnipotentInclusion_val]
  dsimp only [p]
  group

private local instance : MeasurableSpace AP := borel _
private local instance : BorelSpace AP := ⟨rfl⟩
private local instance : MeasurableSpace M := borel _
private local instance : BorelSpace M := ⟨rfl⟩

/-- The image of the orbital measure under the conjugacy map is a positive
multiple of product Haar in the unipotent integral coordinates. -/
theorem exists_pos_map_harrisNormOneWittConstantTermCoordinates
    (μ : Measure G₁) [IsHaarMeasure μ]
    (μH : Measure H) [IsHaarMeasure μH] [IsMulRightInvariant μH]
    (ν : Measure (orbitalQuotient D δ)) (hν : IsCompatible H μ μH ν)
    (μA : Measure AP) [IsHaarMeasure μA] (μM : Measure M) [IsHaarMeasure μM]
    (μJ : Measure HM) [IsHaarMeasure μJ] [IsProbabilityMeasure μJ]
    (μK : Measure K) [IsHaarMeasure μK] :
    ∃ c : ℝ≥0, 0 < c ∧
      ν.map (twistedOrbitFunction (MonoidHom.id G₁) y id) =
        c • (μM.prod ((μN).prod μK)).map (harrisNormOneWittConstantTermCoordinates D C R) := by
  let : T2Space G₁ := t2Space_normOne σ
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  have hι := isClosedEmbedding_harrisNormOneWittUnipotentInclusion D C
  let : LocallyCompactSpace N := hι.locallyCompactSpace
  let : SecondCountableTopology N := hι.isEmbedding.secondCountableTopology
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_harrisNormOneCompact D C)
  let : SecondCountableTopology K := inferInstanceAs (SecondCountableTopology (K : Set G₁))
  let : SecondCountableTopology M :=
    ((isEmbedding_harrisNormOneWittLeviInclusion D C).comp
      (isEmbedding_prodMkRight (Y := M) (1 : AP))).secondCountableTopology
  let : IsHaarMeasure μN := isHaarMeasure_harrisRealUnipotentHaar D C
  obtain ⟨a, ha, hνmap⟩ :=
    exists_pos_eq_smul_map_harrisNormOneIwasawaQuotientMap D C R μ μH ν hν μA μM μJ μN μK
  obtain ⟨c, hc, hLang⟩ :=
    exists_pos_map_harrisRealUnipotentDisplacement_conj D C R.point R.point_regular
  let o := twistedOrbitFunction (MonoidHom.id G₁) y id
  have ho : Measurable o := by
    apply Continuous.measurable
    apply (leftQuotient_isOpenQuotientMap H).isQuotientMap.continuous_iff.mpr
    change Continuous (fun g : G₁ => g⁻¹ * y * g)
    fun_prop
  have hψ : Measurable ψ := (continuous_harrisNormOneIwasawaQuotientMap D C δ).measurable
  let T := wittOrbitalDisplacement D C R
  have hT : Measurable T := (continuous_wittOrbitalDisplacement D C R).measurable
  let Q := harrisNormOneWittConstantTermCoordinates D C R
  have hQ : Measurable Q := (continuous_harrisNormOneWittConstantTermCoordinates D C R).measurable
  let g (m : M) := Prod.map (harrisRealUnipotentDisplacement D C (m.val⁻¹ * R.point * m.val))
    (id : K → K)
  have hg (m : M) : MeasurePreserving (g m) ((μN).prod μK) ((c • μN).prod μK) := by
    have hL : MeasurePreserving (harrisRealUnipotentDisplacement D C (m.val⁻¹ * R.point * m.val))
        μN (c • μN) :=
      ⟨(continuous_harrisRealUnipotentDisplacement D C _).measurable, hLang m.val⟩
    exact hL.prod (MeasurePreserving.id μK)
  have hTpres : MeasurePreserving T (μM.prod ((μN).prod μK)) (c • μM.prod ((μN).prod μK)) := by
    have hgm : Measurable (Function.uncurry g) := measurable_snd.comp hT
    have hh : MeasurePreserving T (μM.prod ((μN).prod μK)) (μM.prod ((c • μN).prod μK)) :=
      (MeasurePreserving.id μM).skew_product hgm (Filter.Eventually.of_forall fun m => (hg m).map_eq)
    simpa only [Measure.prod_smul_left, Measure.prod_smul_right] using hh
  have hcomp : o ∘ ψ = Q ∘ T := funext (orbitalPoint_wittOrbitalDisplacement D C R)
  refine ⟨a * c, mul_pos ha hc, ?_⟩
  change ν.map o = (a * c) • (μM.prod ((μN).prod μK)).map Q
  rw [hνmap, Measure.map_smul a ho.aemeasurable, Measure.map_map ho hψ, hcomp,
    ← Measure.map_map hQ hT, hTpres.map_eq, Measure.map_smul c hQ.aemeasurable, smul_smul]

end Langlands.Shimura.KottwitzReal
