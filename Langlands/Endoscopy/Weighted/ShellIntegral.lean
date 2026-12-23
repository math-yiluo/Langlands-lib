import Langlands.Endoscopy.Weighted.UnitRadical

/-! # A constant weight on the nonintegral radical shell -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory QuotientIntegration
open MulAction ActionOrbital GroupScheme LeviDescentActual LeviLatticeActual Classical
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie ENNReal

universe u i j k
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 10000

namespace RationalLie
attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd unipotentScheme_isAffineHom

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {M : IntegralModel ↥𝒪[F] F G}
  {χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group}
  [IsAffineHom (M.cellLevi χ).X.hom]
  {x : Space (M.cellLevi χ)}

local notation "U" => IntegralModel.subgroupFunctorPoints (Dynamic.unipotent (M.genericCocharacter χ))
local notation "L" => M.cellLevi χ
local notation "ι₀" => rationalPoints.map (M.cellLeviHom χ)
local notation "X" => leviLie M χ x
local notation "R" => lieDiscriminantFactor F x / lieDiscriminantFactor F (X)
local notation "Z" m:arg => leviLie M χ (m⁻¹ • x)
local notation "Y" m:arg t:arg c:arg => (ι₀) m * ((t : rationalPoints G) * (c : rationalPoints G))
local notation "J" g:arg => Set.indicator (lattice M) (fun _ => (1 : ℝ)) ((g : rationalPoints G)⁻¹ • (X))

namespace ToralCell

/-- On integral conjugates the weight vanishes on the integral radical
and is the constant `d` off it. -/
def ShellWeight (M : IntegralModel ↥𝒪[F] F G)
    (χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group)
    [IsAffineHom (M.cellLevi χ).X.hom] (x : Space (M.cellLevi χ))
    (w : rationalPoints G → ℝ) (d : ℝ) : Prop :=
  ∀ (m : rationalPoints (M.cellLevi χ))
    (t : IntegralModel.subgroupFunctorPoints (Dynamic.unipotent (M.genericCocharacter χ)))
    (c : M.integralPoints),
    let g := rationalPoints.map (M.cellLeviHom χ) m * ((t : rationalPoints G) * c)
    g⁻¹ • leviLie M χ x ∈ lattice M →
    w g = if (t : rationalPoints G) ∈ M.integralPoints then 0 else d

variable (A : ToralCell M χ x)

private theorem shell_ratio {r d : ℝ} (hr : 1 ≤ r) (hd : 0 ≤ d) :
    ENNReal.ofReal d * (ENNReal.ofReal r - 1) =
      ENNReal.ofReal (d * (1 - r⁻¹)) * ENNReal.ofReal r := by
  have hp : 0 < r := zero_lt_one.trans_le hr
  have he : d * (1 - r⁻¹) * r = d * (r - 1) := by
    rw [mul_assoc, sub_mul, one_mul, inv_mul_cancel₀ hp.ne']
  rw [← ENNReal.ofReal_mul' hp.le, he, ENNReal.ofReal_mul hd,
    ENNReal.ofReal_sub r zero_le_one, ENNReal.ofReal_one]

omit [LocallyOfFiniteType G.X.hom] in
include A in
/-- The weighted and unweighted Iwasawa fibres have a common ratio,
even when the Levi conjugate is outside the lattice. -/
theorem fibre_shell (du : Measure (U)) [du.IsHaarMeasure]
    (hu : du {t | (t : rationalPoints G) ∈ M.integralPoints} = 1)
    (dk : Measure M.integralPoints) [IsProbabilityMeasure dk]
    {w : rationalPoints G → ℝ} {d : ℝ} (hd : 0 ≤ d) (hr : 1 ≤ R)
    (hw : ShellWeight M χ x w d) (m : rationalPoints (L)) :
    ∫⁻ t, ∫⁻ c, ENNReal.ofReal (w (Y m t c) * J (Y m t c)) ∂dk ∂du =
      ENNReal.ofReal (d * (1 - (R)⁻¹)) * ∫⁻ t, ∫⁻ c, ENNReal.ofReal (J (Y m t c)) ∂dk ∂du := by
  have : Smooth M.group.X.hom := M.isSmooth_of_reductive_localField A.group A.special
  obtain ⟨hv, hs⟩ := A.shift_volume du hu m
  have hm (t : U) (c : M.integralPoints) : (Y m t c)⁻¹ • (X) ∈ lattice M ↔
      (Z m) ∈ lattice M ∧ t ∈ integralShift M χ (Z m) := by
    rw [← mul_assoc, mul_inv_rev, mul_inv_rev, mul_smul,
      smul_mem_lattice M (M.integralPoints.inv_mem c.property), mul_smul,
      ← map_inv, leviLie, smul_targetMapLieHom]
    exact hs t
  by_cases hz : (Z m) ∈ lattice M
  · let S := integralShift M χ (Z m)
    let K := {t : U | (t : rationalPoints G) ∈ M.integralPoints}
    have hK : MeasurableSet K :=
      (M.isOpen_integralPoints_localField.preimage continuous_subtype_val).measurableSet
    obtain ⟨_, hlat, _, ⟨dn, _, hdn⟩⟩ := unipotentHaar A.group M A.special χ
    have hS : MeasurableSet S := hlat.measurableSet.preimage
      (parahoricRadical A.group M χ x A.toral du hu dn hdn m).1.measurable
    have h1 (t : U) (c : M.integralPoints) : ENNReal.ofReal (J (Y m t c)) =
        S.indicator (fun _ => (1 : ℝ≥0∞)) t := by
      by_cases ht : t ∈ S
      · rw [Set.indicator_of_mem ((hm t c).mpr ⟨hz, ht⟩), Set.indicator_of_mem ht,
          ENNReal.ofReal_one]
      · have hn := mt (fun h => ((hm t c).mp h).2) ht
        rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem ht, ENNReal.ofReal_zero]
    have h2 (t : U) (c : M.integralPoints) : ENNReal.ofReal (w (Y m t c) * J (Y m t c)) =
        (S \ K).indicator (fun _ => ENNReal.ofReal d) t := by
      by_cases ht : t ∈ S
      · have hi := (hm t c).mpr ⟨hz, ht⟩
        rw [Set.indicator_of_mem hi, mul_one, hw m t c hi]
        by_cases hk : (t : rationalPoints G) ∈ M.integralPoints
        · rw [ite_eq_left hk, Set.indicator_of_notMem (show t ∉ S \ K from fun h => h.2 hk),
            ENNReal.ofReal_zero]
        · rw [ite_eq_right hk, Set.indicator_of_mem (show t ∈ S \ K from ⟨ht, hk⟩)]
      · have hn := mt (fun h => ((hm t c).mp h).2) ht
        rw [Set.indicator_of_notMem hn, mul_zero, ENNReal.ofReal_zero,
          Set.indicator_of_notMem (show t ∉ S \ K from fun h => ht h.1)]
    simp_rw [h2, h1, lintegral_const, measure_univ, mul_one]
    rw [lintegral_indicator_const (hS.diff hK), lintegral_indicator_const hS,
      one_mul, A.shell_volume du hu m hz, hv]
    exact shell_ratio hr hd
  · have hz' (t : U) (c : M.integralPoints) : J (Y m t c) = 0 :=
      Set.indicator_of_notMem (fun h => hz ((hm t c).mp h).1) _
    simp only [hz', mul_zero, ENNReal.ofReal_zero, lintegral_zero]

end ToralCell

private theorem integral_of_nonneg_weight {Q : Type*} [MeasurableSpace Q] (ν : Measure Q)
    (w f : Q → ℝ) (hw : Measurable w) (hf : Measurable f) (hw0 : ∀ q, 0 ≤ w q)
    (hf0 : ∀ q, 0 ≤ f q) :
    (∫ q, (w q : ℂ) * f q ∂ν) =
      (((∫⁻ q, ENNReal.ofReal (w q * f q) ∂ν).toReal : ℝ) : ℂ) := by
  simp_rw [← Complex.ofReal_mul]
  rw [integral_complex_ofReal,
    integral_eq_lintegral_of_nonneg_ae (f := fun q => w q * f q)
      (Filter.Eventually.of_forall fun q => mul_nonneg (hw0 q) (hf0 q))
      (hw.mul hf).aestronglyMeasurable]

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable [IsAffine (M.cellLevi χ).X.left] [LocallyOfFiniteType (M.cellLevi χ).X.hom]

/-- Integration on the ambient orbit gives the shell weight times the
fraction of the unweighted mass outside the integral radical. -/
theorem CellRow.Comparison.integral_shell {B : CellRow.{u,i,j,k} M χ} {c : B.C}
    {m : B.row.Measures} {ν : Measure (LeftQuotient (B.T c))} (A : B.Comparison c m ν)
    (hc : ToralCell M χ (B.point c))
    (w : LeftQuotient (B.T c) → ℝ) (hm : Measurable w) (hn : ∀ q, 0 ≤ w q)
    {d : ℝ} (hd : 0 ≤ d) (hr : 1 ≤ lieDiscriminantFactor F (B.point c) /
      lieDiscriminantFactor F (B.image c))
    (hw : ToralCell.ShellWeight M χ (B.point c) (fun g => w (Quotient.mk _ g)) d) :
    (∫ q, (w q : ℂ) * orbitFunction (rationalPoints G) (B.image c) (unitTest (lattice M)) q ∂ν) =
      ((d * (1 - (lieDiscriminantFactor F (B.point c) /
        lieDiscriminantFactor F (B.image c))⁻¹) : ℝ) : ℂ) *
      ∫ q, orbitFunction (rationalPoints G) (B.image c) (unitTest (lattice M)) q ∂ν := by
  have : Smooth M.group.X.hom := M.isSmooth_of_reductive_localField A.group A.special
  have hK := M.isOpen_integralPoints_localField
  obtain ⟨_, _, ⟨du, _, hu⟩, _⟩ := unipotentHaar A.group M A.special χ
  have : IsProbabilityMeasure (A.dg.comap (Subtype.val : M.integralPoints → rationalPoints G)) := by
    have i : MeasurableEmbedding (Subtype.val : M.integralPoints → rationalPoints G) :=
      MeasurableEmbedding.subtype_coe hK.measurableSet
    constructor
    rw [i.comap_apply, Set.image_univ, Subtype.range_coe]
    exact A.mass
  let f := orbitFunction (rationalPoints G) (B.image c) ((lattice M).indicator fun _ => (1 : ℝ))
  have hf : Measurable f := measurable_orbitFunction_indicator _ _
    (measurable_unit_orbit _ _ hK (fun _ => smul_mem_lattice M))
  have hf0 : ∀ q, 0 ≤ f q := orbitFunction_indicator_nonneg _ _
  have he : orbitFunction (rationalPoints G) (B.image c) (unitTest (lattice M)) =
      fun q => (f q : ℂ) := funext (orbitFunction_unitTest_eq _ _)
  have h1 := integral_of_nonneg_weight ν (fun _ => 1) f measurable_const hf
    (fun _ => zero_le_one) hf0
  simp only [Complex.ofReal_one, one_mul] at h1
  rw [he, integral_of_nonneg_weight ν w f hm hf hn hf0, h1]
  let r := lieDiscriminantFactor F (B.point c) / lieDiscriminantFactor F (B.image c)
  have hi := @LeviIwasawaProof.leviIwasawa F _ _ _ _ G _ _ A.group M A.special χ _ _
    A.dg A.haar B.dl B.haar du _ A.mass B.mass hu (B.T c) (B.S c) A.stabilizer_eq.le
    A.closed A.stabilizer_eq.ge A.dh A.subgroup A.right (m.dt c) (m.haar c) (m.right c) A.push
    (TwistedSpace.quotientMeasurableSpace (B.T c)) (TwistedSpace.quotientBorelSpace (B.T c))
    (B.row.quot c) (B.row.borelQ c) ν (m.ν c) A.compatible (m.compatible c)
  have hmain : ∫⁻ q, ENNReal.ofReal (w q * f q) ∂ν =
      ENNReal.ofReal (d * (1 - r⁻¹)) * ∫⁻ q, ENNReal.ofReal (f q) ∂ν := by
    rw [hi (fun q => ENNReal.ofReal (w q * f q)) (ENNReal.measurable_ofReal.comp (hm.mul hf)),
      hi (fun q => ENNReal.ofReal (f q)) (ENNReal.measurable_ofReal.comp hf),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun p => hc.fibre_shell du hu (A.dg.comap Subtype.val) hd hr hw p.out
  rw [hmain, ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (mul_nonneg hd (sub_nonneg.mpr (inv_le_one_of_one_le₀ hr))), Complex.ofReal_mul]

end RationalLie
end Langlands.Endoscopy.Weighted
