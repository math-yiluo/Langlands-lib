import Langlands.TraceFormula.SplitOrbitalMatching
import Langlands.BaseChange.RegularTransferMeasures
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Split twisted orbital products with a prescribed centralizer measure -/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

universe v

namespace Langlands.Shimura.KottwitzLocal

attribute [local instance high] leftQuotientBorel
attribute [local instance] leftQuotientBorelSpace

local instance boxCentralizerBorelSpace {X : Type*} [Group X] [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (H : Subgroup X) : BorelSpace H :=
  Subtype.borelSpace (· ∈ H)

/-- A right-invariant measure on a commutative group is left invariant. -/
theorem isMulLeftInvariant_of_forall_mul_comm {G : Type*} [Mul G] [MeasurableSpace G]
    (m : Measure G) [m.IsMulRightInvariant] (h : ∀ a b : G, a * b = b * a) :
    m.IsMulLeftInvariant := by
  constructor
  intro g
  rw [show (g * ·) = (· * g) from funext (fun x => h g x)]
  exact Measure.IsMulRightInvariant.map_mul_right_eq_self g

variable {m : ℕ} {H : Fin m → Type v} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
  [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)] [∀ i, LocallyCompactSpace (H i)]
  [∀ i, SecondCountableTopology (H i)] [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]
  {J X : Type v} [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J]
  [LocallyCompactSpace J] [SecondCountableTopology J] [MeasurableSpace J] [BorelSpace J]
  [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [MeasurableSpace X] [BorelSpace X]
  (D : (∀ i, H i) × J ≃ₜ* X) (θ : ∀ i, H i →* H i) (hθc : ∀ i, Continuous (θ i))
  (θJ : J →* J) (hθJc : Continuous θJ) (Θ : X →* X)
  (hΘ : ∀ p, Θ (D p) = D (piTwist θ p.1, θJ p.2))

include hθc hθJc hΘ in
/-- A twist of `X` that is the product of continuous twists of the factors is continuous. -/
theorem continuous_splitTwist : Continuous Θ := by
  have h : (Θ : X → X) = fun x => D (piTwist θ (D.symm x).1, θJ (D.symm x).2) := by
    funext x
    conv_lhs => rw [← D.apply_symm_apply x]
    exact hΘ _
  rw [h]
  exact D.continuous.comp
    (((continuous_piTwist θ hθc).comp (continuous_fst.comp D.symm.continuous)).prodMk
      (hθJc.comp (continuous_snd.comp D.symm.continuous)))

/-- The box in the twisted centralizer of `δ` of the elements whose components through `D` lie
in sets `B i ⊆ H i` and whose component in `J` lies in `V ⊆ J`. -/
def splitCentralizerValueBox (δ : X) (B : ∀ i, Set (H i)) (V : Set J) :
    Set (twistedCentralizer Θ δ) :=
  {c | (∀ i, (D.symm (c : X)).1 i ∈ B i) ∧ (D.symm (c : X)).2 ∈ V}

/-- The twisted orbital integral of `F` at `δ` for the quotient measure `ν`, multiplied by the
real mass of a set `Z` of the twisted centralizer for a centralizer measure `M`. Rescaling `M` by
`c ≠ 0` and `ν` by `c⁻¹` leaves it unchanged (`massWeightedTwistedOrbitalIntegral_smul`), so for
`ν` compatible with `M` it does not depend on the scale of `M`. -/
def massWeightedTwistedOrbitalIntegral (δ : X) (M : Measure (twistedCentralizer Θ δ))
    (Z : Set (twistedCentralizer Θ δ)) (ν : Measure (LeftQuotient (twistedCentralizer Θ δ)))
    (F : X → ℂ) : ℂ :=
  ((M Z).toReal : ℂ) * twistedOrbitalIntegral Θ δ ν F

/-- Rescaling the centralizer measure by `c ≠ 0` and the quotient measure by `c⁻¹` does not
change the mass-weighted twisted orbital integral. -/
theorem massWeightedTwistedOrbitalIntegral_smul (δ : X) (M : Measure (twistedCentralizer Θ δ))
    (Z : Set (twistedCentralizer Θ δ)) (ν : Measure (LeftQuotient (twistedCentralizer Θ δ)))
    (F : X → ℂ) (c : ℝ≥0) (hc : c ≠ 0) :
    massWeightedTwistedOrbitalIntegral Θ δ (c • M) Z (c⁻¹ • ν) F =
      massWeightedTwistedOrbitalIntegral Θ δ M Z ν F := by
  unfold massWeightedTwistedOrbitalIntegral
  rw [twistedOrbitalIntegral_smul_measure Θ δ ν c⁻¹ F, Measure.smul_apply, ENNReal.smul_def,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, Complex.real_smul]
  have hc' : ((c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc
  push_cast
  field_simp

section Box

variable [SecondCountableTopology X] [LocallyCompactSpace X] [T2Space X] (δ : X)
  (p : (∀ i, H i) × J) (hp : D.symm δ = p)
  (hcomm : ∀ c d : twistedCentralizer Θ δ, c * d = d * c)
  (μ : ∀ i, Measure (H i)) [∀ i, SigmaFinite (μ i)] [∀ i, IsFiniteMeasureOnCompacts (μ i)]
  (mC : ∀ i, Measure (twistedCentralizer (θ i) (p.1 i)))
  [∀ i, IsMulRightInvariant (mC i)] [∀ i, IsFiniteMeasureOnCompacts (mC i)]
  [∀ i, (mC i).IsOpenPosMeasure]
  (ν : ∀ i, Measure (LeftQuotient (twistedCentralizer (θ i) (p.1 i))))
  (hν : ∀ i, IsCompatible (twistedCentralizer (θ i) (p.1 i)) (μ i) (mC i) (ν i))
  (μJ : Measure J) [IsHaarMeasure μJ] [μJ.Regular] (U : OpenSubgroup J)
  (hU : IsCompact (U : Set J)) (hθU : ∀ k ∈ U, θJ k ∈ U) (hδU : p.2 ∈ U)
  (mJ : Measure (twistedCentralizer θJ p.2)) [IsHaarMeasure mJ] [mJ.Regular]
  [IsMulRightInvariant mJ]
  (νJ : Measure (LeftQuotient (twistedCentralizer θJ p.2)))
  (hνJ : IsCompatible (twistedCentralizer θJ p.2) μJ mJ νJ)
  (hcoset : IsTwistedCosetCondition θJ p.2 (U : Set J))
  (M : Measure (twistedCentralizer Θ δ)) [IsHaarMeasure M] [IsMulRightInvariant M]

include hθc hθJc hΘ hp hcomm hν hU hθU hδU hνJ hcoset in
/-- **Haar scalar of a split centralizer.** Let `δ ∈ X` have components `p` through `D` and a
commutative twisted centralizer, and let `M` be a right-invariant Haar measure on it. There is
`c > 0` such that the `M`-mass of every value box `{c | c_i ∈ B i, c_J ∈ U}` is
`c · (Π i, mC i (C_i ∩ B i)) · mJ (C_J ∩ U)`, and such that for every quotient measure `νM`
compatible with `M` and `s · D_*((Π i, μ i) × μ_J)`, `c` times the twisted orbital integral of
the product function `x ↦ (Π i, f i (x_i)) · 1_U(x_J)` is `s` times the product of the local
twisted orbital integrals times `μ_J(U) / mJ(C_J ∩ U)`. -/
theorem exists_scalar_splitCentralizerValueBox :
    ∃ c : ℝ≥0, 0 < c ∧
      (∀ B : ∀ i, Set (H i), (∀ i, MeasurableSet (B i)) →
        M (splitCentralizerValueBox D Θ δ B (U : Set J)) =
          c * ((∏ i, mC i (Subtype.val ⁻¹' B i)) * mJ (Subtype.val ⁻¹' (U : Set J)))) ∧
      ∀ (s : ℝ≥0) (νM : Measure (LeftQuotient (twistedCentralizer Θ δ))),
        IsCompatible (twistedCentralizer Θ δ) (s • Measure.map D ((Measure.pi μ).prod μJ)) M νM →
        ∀ f : ∀ i, H i → ℂ,
          (c : ℂ) * twistedOrbitalIntegral Θ δ νM (splitProductFunction D f (U : Set J)) =
            (s : ℂ) * ((∏ i, twistedOrbitalIntegral (θ i) (p.1 i) (ν i) (f i)) *
              (((μJ (U : Set J) / mJ (Subtype.val ⁻¹' (U : Set J))).toReal : ℝ) : ℂ)) := by
  classical
  subst hp
  obtain ⟨M', ν', hM'f, hM'o, hR', hc', hTO', hB'⟩ := splitTwistedOrbital_product D θ hθc θJ
    hθJc Θ hΘ δ μ mC ν hν μJ U hU hθU hδU mJ νJ hνJ hcoset
  have hΘc : Continuous Θ := continuous_splitTwist D θ hθc θJ hθJc Θ hΘ
  have hCclosed : IsClosed (twistedCentralizer Θ δ : Set X) :=
    isClosed_twistedCentralizer Θ hΘc δ
  let _ : LocallyCompactSpace (twistedCentralizer Θ δ) := hCclosed.locallyCompactSpace
  let _ : SecondCountableTopology (twistedCentralizer Θ δ) :=
    inferInstanceAs (SecondCountableTopology (twistedCentralizer Θ δ : Set X))
  let _ : IsMulRightInvariant M' := hR'
  let _ : IsFiniteMeasureOnCompacts M' := hM'f
  let _ : M'.IsOpenPosMeasure := hM'o
  let _ : IsMulLeftInvariant M' := isMulLeftInvariant_of_forall_mul_comm M' hcomm
  let _ : IsHaarMeasure M' := { }
  -- Haar uniqueness on the commutative centralizer.
  set c := haarScalarFactor M M' with hc_def
  have hMeq : M = c • M' := isMulLeftInvariant_eq_smul M M'
  have hcpos : 0 < c := haarScalarFactor_pos_of_isHaarMeasure M M'
  refine ⟨c, hcpos, fun B hB => ?_, fun s νM hνM f => ?_⟩
  · have hBmeas : ∀ i, MeasurableSet
        (Subtype.val ⁻¹' B i : Set (twistedCentralizer (θ i) ((D.symm δ).1 i))) :=
      fun i => (hB i).preimage measurable_subtype_coe
    have hUmeas : MeasurableSet
        (Subtype.val ⁻¹' (U : Set J) : Set (twistedCentralizer θJ (D.symm δ).2)) :=
      U.isOpen.measurableSet.preimage measurable_subtype_coe
    have hbox : M' (splitCentralizerValueBox D Θ δ B (U : Set J)) =
        (∏ i, mC i (Subtype.val ⁻¹' B i)) * mJ (Subtype.val ⁻¹' (U : Set J)) :=
      hB' (fun i => Subtype.val ⁻¹' B i) hBmeas (Subtype.val ⁻¹' (U : Set J)) hUmeas
    rw [hMeq, Measure.smul_apply, hbox, ENNReal.smul_def, smul_eq_mul]
  · have hscale : c • νM = s • ν' :=
      IsCompatible.smul_eq_smul hCclosed hc' hνM rfl hMeq
    set F : X → ℂ := splitProductFunction D f (U : Set J) with hF
    have h1 := twistedOrbitalIntegral_smul_measure Θ δ νM c F
    have h2 := twistedOrbitalIntegral_smul_measure Θ δ ν' s F
    rw [hscale] at h1
    rw [h1] at h2
    have hTO : twistedOrbitalIntegral Θ δ ν' F = _ := hTO' f
    have h3 : (c : ℂ) * twistedOrbitalIntegral Θ δ νM F =
        (s : ℂ) * twistedOrbitalIntegral Θ δ ν' F := by
      simpa [Complex.real_smul] using h2
    rw [h3, hTO]

include hθJc hU in
/-- The tail centralizer mass `mJ (C_J ∩ U)` of a compact open subgroup is positive and
finite. -/
theorem splitTailMass_toReal_ne_zero : (mJ (Subtype.val ⁻¹' (U : Set J))).toReal ≠ 0 := by
  have hJclosed : IsClosed (twistedCentralizer θJ p.2 : Set J) :=
    isClosed_twistedCentralizer θJ hθJc _
  have hCU_ne_top : mJ (Subtype.val ⁻¹' (U : Set J)) ≠ ∞ :=
    (hJclosed.isClosedEmbedding_subtypeVal.isCompact_preimage hU).measure_lt_top.ne
  have hCU_ne_zero : mJ (Subtype.val ⁻¹' (U : Set J)) ≠ 0 :=
    (U.isOpen.preimage continuous_subtype_val).measure_ne_zero mJ ⟨1, by simp⟩
  exact ENNReal.toReal_ne_zero.mpr ⟨hCU_ne_zero, hCU_ne_top⟩

include hθc hθJc hΘ hp hcomm hν hU hθU hδU hνJ hcoset in
/-- If every local box `C_i ∩ B i` has positive finite mass, so does the value box in the
twisted centralizer of `δ`: its real `M`-mass is nonzero. -/
theorem measure_splitCentralizerValueBox_toReal_ne_zero (B : ∀ i, Set (H i))
    (hB : ∀ i, MeasurableSet (B i)) (hB0 : ∀ i, mC i (Subtype.val ⁻¹' B i) ≠ 0)
    (hBtop : ∀ i, mC i (Subtype.val ⁻¹' B i) ≠ ∞) :
    (M (splitCentralizerValueBox D Θ δ B (U : Set J))).toReal ≠ 0 := by
  obtain ⟨c, hc, hbox, -⟩ := exists_scalar_splitCentralizerValueBox D θ hθc θJ hθJc Θ hΘ δ p hp
    hcomm μ mC ν hν μJ U hU hθU hδU mJ νJ hνJ hcoset M
  have hJ := splitTailMass_toReal_ne_zero θJ hθJc p U hU mJ
  rw [hbox B hB, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.coe_toReal]
  refine mul_ne_zero (by exact_mod_cast hc.ne') (mul_ne_zero ?_ hJ)
  exact Finset.prod_ne_zero_iff.mpr fun i _ => ENNReal.toReal_ne_zero.mpr ⟨hB0 i, hBtop i⟩

include hθc hθJc hΘ hp hcomm hν hU hθU hδU hνJ hcoset in
/-- **Split orbital product for a prescribed centralizer measure.** Let `X ≃ (Π i, H i) × J`
with twists acting factorwise, and let `δ ∈ X` have components `p` through `D`, commutative
twisted centralizer `C`, component in `J` in a compact open subgroup `U` stable under `θJ`, and
the twisted coset condition for `U`. Let `μX = s · D_*((Π i, μ i) × μ_J)` and let `νM` be
compatible with `μX` and a right-invariant Haar measure `M` on `C`. For local quotient measures
`ν i` compatible with `μ i` and right-invariant centralizer measures `mC i`, and measurable sets
`B i ⊆ H i`, the twisted orbital integral at `δ` of `x ↦ (Π i, f i (x_i)) · 1_U(x_J)` weighted
by the real `M`-mass of the box `{c | c_i ∈ B i, c_J ∈ U}` is
`s · (Π i, mC i (C_i ∩ B i)) · μ_J(U)` (real masses) times the product of the local twisted
orbital integrals. -/
theorem massWeightedTwistedOrbitalIntegral_splitValueBox (s : ℝ≥0) (μX : Measure X)
    (hμX : μX = s • Measure.map D ((Measure.pi μ).prod μJ))
    (νM : Measure (LeftQuotient (twistedCentralizer Θ δ)))
    (hνM : IsCompatible (twistedCentralizer Θ δ) μX M νM)
    (B : ∀ i, Set (H i)) (hB : ∀ i, MeasurableSet (B i)) (f : ∀ i, H i → ℂ) :
    massWeightedTwistedOrbitalIntegral Θ δ M (splitCentralizerValueBox D Θ δ B (U : Set J)) νM
        (splitProductFunction D f (U : Set J)) =
      (s : ℂ) * (∏ i, ((mC i (Subtype.val ⁻¹' B i)).toReal : ℂ)) *
        ((μJ (U : Set J)).toReal : ℂ) *
        ∏ i, twistedOrbitalIntegral (θ i) (p.1 i) (ν i) (f i) := by
  obtain ⟨c, hc, hbox, hTO⟩ := exists_scalar_splitCentralizerValueBox D θ hθc θJ hθJc Θ hΘ δ p hp
    hcomm μ mC ν hν μJ U hU hθU hδU mJ νJ hνJ hcoset M
  subst hμX
  have hTOf := hTO s νM hνM f
  have hJ := splitTailMass_toReal_ne_zero θJ hθJc p U hU mJ
  have hJc : ((mJ (Subtype.val ⁻¹' (U : Set J))).toReal : ℂ) ≠ 0 := by exact_mod_cast hJ
  unfold massWeightedTwistedOrbitalIntegral
  rw [hbox B hB, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.coe_toReal]
  push_cast
  calc ((c : ℂ) * ((∏ i, ((mC i (Subtype.val ⁻¹' B i)).toReal : ℂ)) *
          ((mJ (Subtype.val ⁻¹' (U : Set J))).toReal : ℂ))) *
          twistedOrbitalIntegral Θ δ νM (splitProductFunction D f (U : Set J))
      = ((∏ i, ((mC i (Subtype.val ⁻¹' B i)).toReal : ℂ)) *
          ((mJ (Subtype.val ⁻¹' (U : Set J))).toReal : ℂ)) *
          ((c : ℂ) * twistedOrbitalIntegral Θ δ νM (splitProductFunction D f (U : Set J))) := by
        ring
    _ = ((∏ i, ((mC i (Subtype.val ⁻¹' B i)).toReal : ℂ)) *
          ((mJ (Subtype.val ⁻¹' (U : Set J))).toReal : ℂ)) *
          ((s : ℂ) * ((∏ i, twistedOrbitalIntegral (θ i) (p.1 i) (ν i) (f i)) *
            (((μJ (U : Set J) / mJ (Subtype.val ⁻¹' (U : Set J))).toReal : ℝ) : ℂ))) := by
        rw [hTOf]
    _ = _ := by
        rw [ENNReal.toReal_div]
        push_cast
        field_simp

end Box

end Langlands.Shimura.KottwitzLocal
