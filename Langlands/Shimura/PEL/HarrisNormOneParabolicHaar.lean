import Langlands.Analysis.Local.CompactFactorizationModularComparison
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.IwasawaIntegration
import Langlands.Shimura.PEL.HarrisNonEllipticWittForm
import Langlands.Shimura.PEL.HarrisNormOneParabolicFactorization

/-! # Levi and radical coordinates on the signed norm-one parabolic -/

noncomputable section

open NumberField MeasureTheory MeasureTheory.Measure Topology
open scoped Classical NNReal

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

local notation "hr" => Nat.succ_pos r
local notation "G₁" => normOne D.rationalInvolution
local notation "P" => harrisRealIsotropicLineStabilizer D C hr
local notation "P₀" => harrisNormOneParabolic D C
local notation "P₁" => harrisNormOneIsotropicLineStabilizer D C hr
local notation "π" => harrisRealParabolicProjection D C
local notation "l" => harrisRealLeviRetraction D C
local notation "S" => harrisRealLeviSplit D C
local notation "N" => (harrisRealParabolicProjection D C).ker
local notation "M" => harrisRealNormalizedLevi D C
local notation "K" => harrisNormOneCompact D C
local notation "AP" => Multiplicative ℝ

/-- The Witt Levi restricted to the signed norm-one parabolic. -/
abbrev harrisNormOneWittLevi : Subgroup P₀ :=
  (harrisRealWittLeviSubgroup D C).subgroupOf P₀

/-- The unipotent radical as a subgroup of the signed norm-one parabolic. -/
abbrev harrisNormOneWittUnipotent : Subgroup P₀ := (N).subgroupOf P₀

local notation "L₀" => harrisNormOneWittLevi D C
local notation "N₀" => harrisNormOneWittUnipotent D C

private theorem split_fixed (t : AP) : l (S t) = S t :=
  (harrisRealLeviRetraction_eq_iff D C _ _).mpr (harrisRealParabolicProjection_levi D C _)

private theorem compact_fixed (m : M) : l m.val = m.val :=
  ((mem_harrisRealNormalizedLevi_iff D C m.val).mp m.property).1.1

private theorem unipotent_retract (n : N) : l n.val = 1 := by
  rw [← map_one l]
  exact (harrisRealLeviRetraction_eq_iff D C _ _).mpr
    (n.property.trans (map_one π).symm)

/-- Split and compact Levi multiplication is an isomorphism of topological groups. -/
def harrisNormOneWittLeviProduct : (AP × M) ≃ₜ* L₀ := by
  let e := harrisNormOneParabolicProduct D C
  refine
    { toFun := fun x => ⟨e (x.1, 1, x.2), ?_⟩
      invFun := fun p => ((e.symm p.val).1, (e.symm p.val).2.2)
      left_inv := ?_
      right_inv := ?_
      map_mul' := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · change l (S x.1 * (1 : P) * x.2.val) = S x.1 * (1 : P) * x.2.val
    rw [mul_one, map_mul, split_fixed, compact_fixed]
  · intro x
    simp
  · intro p
    let q := e.symm p.val
    have hq : (e q).val = p.val.val := congrArg Subtype.val (e.apply_symm_apply p.val)
    have hp : l p.val.val = p.val.val := p.property
    have hl : l (e q).val = S q.1 * q.2.2.val := by
      change l (S q.1 * q.2.1.val * q.2.2.val) = S q.1 * q.2.2.val
      rw [map_mul, map_mul, split_fixed, unipotent_retract, compact_fixed, mul_one]
    apply Subtype.ext
    apply Subtype.ext
    change S q.1 * (1 : P) * q.2.2.val = p.val.val
    rw [mul_one, ← hl, hq, hp]
  · intro x y
    have hc : Commute (S y.1) x.2.val := by
      simpa only [compact_fixed D C x.2] using harrisRealLeviSplit_commute D C y.1 x.2.val
    apply Subtype.ext
    apply Subtype.ext
    change S (x.1 * y.1) * (1 : P) * (x.2.val * y.2.val) =
      (S x.1 * (1 : P) * x.2.val) * (S y.1 * (1 : P) * y.2.val)
    simp only [map_mul, mul_one, mul_assoc]
    rw [← mul_assoc (S y.1), hc.eq, mul_assoc]
  · exact (e.continuous.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))).subtype_mk _
  · have h := e.symm.continuous.comp (continuous_subtype_val : Continuous fun p : L₀ => p.val)
    exact (continuous_fst.comp h).prodMk ((continuous_snd.comp continuous_snd).comp h)

@[simp]
theorem harrisNormOneWittLeviProduct_val (x : AP × M) :
    (harrisNormOneWittLeviProduct D C x).val.val = S x.1 * x.2.val := by
  change S x.1 * (1 : P) * x.2.val = _
  rw [mul_one]

/-- Changing the ambient group of the radical preserves its topology and multiplication. -/
def harrisNormOneWittUnipotentEquiv : N₀ ≃ₜ* N where
  toMulEquiv := Subgroup.subgroupOfEquivOfLe (harrisRealParabolicKernel_le_normOneParabolic D C)
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private def conjugateUnipotent (m : P) (n : N) : N :=
  ⟨m * n.val * m⁻¹, (MonoidHom.normal_ker π).conj_mem n.val n.property m⟩

private theorem continuous_conjugateUnipotent :
    Continuous fun q : P × N => conjugateUnipotent D C q.1 q.2 := by
  let : Module.Finite ℚ A := D.finite_rat
  exact ((continuous_fst.mul (continuous_subtype_val.comp continuous_snd)).mul
    continuous_fst.inv).subtype_mk _

private def reorder : ((AP × M) × N) ≃ₜ (AP × N × M) where
  toFun x := (x.1.1, conjugateUnipotent D C x.1.2.val x.2, x.1.2)
  invFun x := ((x.1, x.2.2), conjugateUnipotent D C x.2.2.val⁻¹ x.2.1)
  left_inv := by
    rintro ⟨⟨t, m⟩, n⟩
    refine Prod.ext ?_ ?_
    · rfl
    apply Subtype.ext
    change m.val⁻¹ * (m.val * n.val * m.val⁻¹) * (m.val⁻¹)⁻¹ = n.val
    group
  right_inv := by
    rintro ⟨t, n, m⟩
    refine Prod.ext ?_ ?_
    · rfl
    refine Prod.ext ?_ ?_
    · apply Subtype.ext
      change m.val * (m.val⁻¹ * n.val * (m.val⁻¹)⁻¹) * m.val⁻¹ = n.val
      group
    · rfl
  continuous_toFun := by
    have hm := continuous_snd.comp (continuous_fst : Continuous fun x : (AP × M) × N => x.1)
    have h := (continuous_conjugateUnipotent D C).comp
      ((continuous_subtype_val.comp hm).prodMk continuous_snd)
    exact (continuous_fst.comp continuous_fst).prodMk (h.prodMk hm)
  continuous_invFun := by
    let : Module.Finite ℚ A := D.finite_rat
    have hm := continuous_snd.comp (continuous_snd : Continuous fun x : AP × N × M => x.2)
    have h := (continuous_conjugateUnipotent D C).comp
      ((continuous_subtype_val.comp hm).inv.prodMk (continuous_fst.comp continuous_snd))
    exact (continuous_fst.prodMk hm).prodMk h

/-- Multiplication in split, compact Levi, and unipotent order. -/
def harrisNormOneLeviUnipotentProduct : ((AP × M) × N) ≃ₜ P₀ :=
  (reorder D C).trans (harrisNormOneParabolicProduct D C)

@[simp]
theorem harrisNormOneLeviUnipotentProduct_val (x : (AP × M) × N) :
    (harrisNormOneLeviUnipotentProduct D C x).val = S x.1.1 * x.1.2.val * x.2.val := by
  change S x.1.1 * (x.1.2.val * x.2.val * x.1.2.val⁻¹) * x.1.2.val = _
  group

private def leviUnipotent : L₀ × N₀ ≃ₜ P₀ :=
  ((harrisNormOneWittLeviProduct D C).symm.toHomeomorph.prodCongr
    (harrisNormOneWittUnipotentEquiv D C).toHomeomorph).trans (harrisNormOneLeviUnipotentProduct D C)

private theorem leviUnipotent_apply (q : L₀ × N₀) :
    leviUnipotent D C q = q.1.val * q.2.val := by
  apply Subtype.ext
  let x := (harrisNormOneWittLeviProduct D C).symm q.1
  have hx : (harrisNormOneWittLeviProduct D C x).val.val = q.1.val.val :=
    congrArg (fun p : L₀ => p.val.val) ((harrisNormOneWittLeviProduct D C).apply_symm_apply q.1)
  change (harrisNormOneLeviUnipotentProduct D C
    (x, harrisNormOneWittUnipotentEquiv D C q.2)).val = q.1.val.val * q.2.val.val
  rw [harrisNormOneLeviUnipotentProduct_val, ← harrisNormOneWittLeviProduct_val D C x, hx]
  rfl

theorem isClosedEmbedding_harrisNormOneParabolicInclusion :
    IsClosedEmbedding (harrisNormOneParabolicInclusion D C) := by
  have hP : IsClosed (P₁ : Set G₁) :=
    (isClosed_harrisRealIsotropicLineStabilizer D C hr).preimage continuous_subtype_val
  exact hP.isClosedEmbedding_subtypeVal.comp
    (harrisNormOneParabolicEquiv D C).symm.toHomeomorph.isClosedEmbedding

section Haar

private local instance : MeasurableSpace AP := borel _
private local instance : BorelSpace AP := ⟨rfl⟩
private local instance : MeasurableSpace M := borel _
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel _
private local instance : BorelSpace N := ⟨rfl⟩
private local instance : MeasurableSpace P₀ := borel _
private local instance : BorelSpace P₀ := ⟨rfl⟩

private theorem isClosed_normOneWittUnipotent : IsClosed (N₀ : Set P₀) := by
  change IsClosed {p : P₀ | π p.val = 1}
  exact isClosed_eq ((continuous_harrisRealParabolicProjection D C).comp continuous_subtype_val)
    continuous_const

private theorem normOneWittLevi_le_normalizer :
    L₀ ≤ Subgroup.normalizer (N₀ : Set P₀) := by
  let : (N₀).Normal := (MonoidHom.normal_ker π).comap (P₀).subtype
  rw [Subgroup.normalizer_eq_top]
  exact le_top

/-- In the order \(a m n\), the product of the three left Haar measures is a left
Haar measure on the signed norm-one parabolic. -/
theorem isHaarMeasure_map_harrisNormOneLeviUnipotentProduct
    (μA : Measure AP) [IsHaarMeasure μA] (μM : Measure M) [IsHaarMeasure μM]
    (μN : Measure N) [IsHaarMeasure μN] :
    IsHaarMeasure (Measure.map (harrisNormOneLeviUnipotentProduct D C)
      ((μA.prod μM).prod μN)) := by
  let : Module.Finite ℚ A := D.finite_rat
  let : T2Space G₁ := t2Space_normOne D.rationalInvolution
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne D.rationalInvolution
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne D.rationalInvolution
  let hι := isClosedEmbedding_harrisNormOneParabolicInclusion D C
  let : T2Space P₀ := hι.isEmbedding.t2Space
  let : LocallyCompactSpace P₀ := hι.locallyCompactSpace
  let : SecondCountableTopology P₀ := hι.isEmbedding.secondCountableTopology
  let : SecondCountableTopology L₀ := inferInstanceAs (SecondCountableTopology (L₀ : Set P₀))
  let : SecondCountableTopology N₀ := inferInstanceAs (SecondCountableTopology (N₀ : Set P₀))
  let : LocallyCompactSpace N₀ := (isClosed_normOneWittUnipotent D C).locallyCompactSpace
  let eL := harrisNormOneWittLeviProduct D C
  let eN := (harrisNormOneWittUnipotentEquiv D C).symm
  let : LocallyCompactSpace L₀ := eL.symm.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  let : SecondCountableTopology N := eN.toHomeomorph.isEmbedding.secondCountableTopology
  let : LocallyCompactSpace N := eN.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  let μL := (μA.prod μM).map eL
  let μU := μN.map eN
  let : IsHaarMeasure μL := eL.isHaarMeasure_map _
  let : IsHaarMeasure μU := eN.isHaarMeasure_map _
  let ψ := leviUnipotent D C
  have hψ : IsHaarMeasure ((μL.prod μU).map ψ) := by
    refine { toIsOpenPosMeasure := ψ.continuous.isOpenPosMeasure_map ψ.surjective
             lt_top_of_isCompact := ?_
             toIsMulLeftInvariant := ⟨?_⟩ }
    · intro s hs
      rw [Measure.map_apply ψ.continuous.measurable hs.measurableSet]
      exact (ψ.isCompact_preimage.mpr hs).measure_lt_top
    · intro p
      obtain ⟨x, hx⟩ := ψ.surjective p⁻¹
      let hn := normOneWittLevi_le_normalizer D C
      let T := HarishChandraSchwartz.leviUnipotentShift hn x
      have hT : MeasurePreserving T (μL.prod μU) (μL.prod μU) :=
        HarishChandraSchwartz.measurePreserving_leviUnipotentShift hn x
      have hmul : Measurable (fun q : P₀ => p * q) := (continuous_const.mul continuous_id).measurable
      have hcomp : (fun q : P₀ => p * q) ∘ ψ = ψ ∘ T := by
        funext q
        have h := HarishChandraSchwartz.leviUnipotentMul_shift hn x q
        change (T q).1.val * (T q).2.val = (x.1.val * x.2.val)⁻¹ * (q.1.val * q.2.val) at h
        change p * leviUnipotent D C q = leviUnipotent D C (T q)
        calc
          _ = (ψ x)⁻¹ * ψ q := by rw [hx, inv_inv]
          _ = _ := by simpa only [ψ, leviUnipotent_apply] using h.symm
      rw [Measure.map_map hmul ψ.continuous.measurable, hcomp,
        ← Measure.map_map ψ.continuous.measurable hT.measurable, hT.map_eq]
  change IsHaarMeasure (((μA.prod μM).prod μN).map (harrisNormOneLeviUnipotentProduct D C))
  have hcomp : ψ ∘ Prod.map eL eN = harrisNormOneLeviUnipotentProduct D C := by
    funext x
    change leviUnipotent D C (eL x.1, eN x.2) = harrisNormOneLeviUnipotentProduct D C x
    rw [leviUnipotent_apply]
    apply Subtype.ext
    change (harrisNormOneWittLeviProduct D C x.1).val.val * (eN x.2).val.val =
      (harrisNormOneLeviUnipotentProduct D C x).val
    rw [harrisNormOneWittLeviProduct_val, harrisNormOneLeviUnipotentProduct_val]
    rfl
  have heL : Measurable (eL : AP × M → L₀) := eL.continuous.measurable
  have heN : Measurable (eN : N → N₀) := eN.continuous.measurable
  have hprod : μL.prod μU = Measure.map (Prod.map eL eN) ((μA.prod μM).prod μN) :=
    Measure.map_prod_map _ _ heL heN
  rw [hprod, Measure.map_map ψ.continuous.measurable (heL.prodMap heN), hcomp] at hψ
  exact hψ

/-- Split, compact Levi, radical, and right compact coordinates on the signed
norm-one group. -/
def harrisNormOneIwasawaMul (x : ((AP × M) × N) × K) : G₁ :=
  harrisNormOneParabolicInclusion D C (harrisNormOneLeviUnipotentProduct D C x.1) * x.2.val

theorem continuous_harrisNormOneIwasawaMul : Continuous (harrisNormOneIwasawaMul D C) := by
  let : Module.Finite ℚ A := D.finite_rat
  exact ((continuous_harrisNormOneParabolicInclusion D C).comp
    ((harrisNormOneLeviUnipotentProduct D C).continuous.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)

/-- In split, compact Levi, radical, and right compact order, Haar measure on the
signed norm-one group is a positive multiple of the product pushforward. -/
theorem exists_pos_eq_smul_map_harrisNormOneIwasawaMul
    (μ : Measure G₁) [IsHaarMeasure μ] (μA : Measure AP) [IsHaarMeasure μA]
    (μM : Measure M) [IsHaarMeasure μM] (μN : Measure N) [IsHaarMeasure μN]
    (μK : Measure K) [IsHaarMeasure μK] :
    ∃ c : ℝ≥0, 0 < c ∧ μ = c • Measure.map (harrisNormOneIwasawaMul D C)
      (((μA.prod μM).prod μN).prod μK) := by
  let : Module.Finite ℚ A := D.finite_rat
  let : T2Space G₁ := t2Space_normOne D.rationalInvolution
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne D.rationalInvolution
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne D.rationalInvolution
  let hι := isClosedEmbedding_harrisNormOneParabolicInclusion D C
  let : T2Space P₀ := hι.isEmbedding.t2Space
  let : LocallyCompactSpace P₀ := hι.locallyCompactSpace
  let : SecondCountableTopology P₀ := hι.isEmbedding.secondCountableTopology
  let : SecondCountableTopology N₀ := inferInstanceAs (SecondCountableTopology (N₀ : Set P₀))
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_harrisNormOneCompact D C)
  let : LocallyCompactSpace N₀ := (isClosed_normOneWittUnipotent D C).locallyCompactSpace
  let eN := harrisNormOneWittUnipotentEquiv D C
  let : SecondCountableTopology N := eN.symm.toHomeomorph.isEmbedding.secondCountableTopology
  let : LocallyCompactSpace N := eN.symm.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  let eP := harrisNormOneLeviUnipotentProduct D C
  let μP := ((μA.prod μM).prod μN).map eP
  let : IsHaarMeasure μP :=
    isHaarMeasure_map_harrisNormOneLeviUnipotentProduct D C μA μM μN
  have hs : ∀ g : G₁, ∃ p : P₀, ∃ k ∈ K,
      harrisNormOneParabolicInclusion D C p * k = g := by
    intro g
    obtain ⟨⟨q, k⟩, h⟩ := surjective_harrisNormOneParabolicProduct_mul_compact D C g
    exact ⟨harrisNormOneParabolicProduct D C q, k.val, k.property, h⟩
  obtain ⟨c, hc, hμ⟩ := CompactFactorization.exists_pos_eq_smul_map_hom_mul_prod μ
    (harrisNormOneParabolicInclusion D C) hι K (isCompact_harrisNormOneCompact D C) hs μP μK
  refine ⟨c, hc, hμ.trans ?_⟩
  have hm : Measurable fun p : P₀ × K =>
      harrisNormOneParabolicInclusion D C p.1 * (p.2 : G₁) :=
    ((hι.continuous.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).measurable
  have hprod : μP.prod μK =
      Measure.map (Prod.map eP id) (((μA.prod μM).prod μN).prod μK) := by
    rw [← Measure.map_prod_map _ _ eP.continuous.measurable measurable_id, Measure.map_id]
  rw [hprod, Measure.map_map hm (eP.continuous.measurable.prodMap measurable_id)]
  rfl

end Haar

end Langlands.Shimura.KottwitzReal
