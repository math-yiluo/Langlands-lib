import Langlands.Representation.RealReductive.TwistedWeylTransport
import Langlands.Representation.RealReductive.TwistedWeylWeights
import Langlands.Representation.RealReductive.TwistedWeylIntegral

/-! # The Weyl formula in the canonical inverse-adjoint coordinates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.TwistedWeyl

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.TraceFormula
open Langlands.LinearLieGroup Langlands.QuotientIntegration
open MeasureTheory MeasureTheory.Measure Set _root_.Topology
open scoped ENNReal Matrix.Norms.L2Operator

variable {n : ℕ} {P : Subgroup (ComplexGroup n)}
  {hP : ∀ (g : ComplexGroup n), g ∈ P → (compactInvolution n).inverseUnits g ∈ P}
variable {a : ComplexGroup n} (hTP : squareTorus a ≤ P)
variable {W : Submodule ℝ (MatrixAlgebra n)}

local notation "E" => liftToExtension P hP
local notation "H" => torusInExtension P hP a
local notation "T" => squareTorus a
local notation "G" => ComplexGroup n
local notation "K" => AlgebraInvolution.unitary (compactInvolution n)
local notation "κ" => compactInvolution n
local notation "Reg" => ClozelRealPlace.IsRegular
local notation "ee" => evenIn P hP
local notation "oo" => oddIn P hP
local notation "et" => evenT P hP hTP
local notation "ot" => oddT P hP hTP

/-- Left Haar invariance implies right invariance when the group operation is commutative. -/
theorem isMulRightInvariant_abelian {U : Type*} [Group U] [MeasurableSpace U]
    (μ : Measure U) [μ.IsMulLeftInvariant] (hc : ∀ x y : U, x * y = y * x) : μ.IsMulRightInvariant := by
  constructor
  intro x
  convert map_mul_left_eq_self μ x using 2
  exact funext fun y => hc y x

set_option maxHeartbeats 700000 in
/-- The twisted Weyl formula after right translation by the Hermitian twist unit. -/
theorem canonicalTwistedWeylFormula
    (hKP : K ≤ P) (ha : a ∈ K) (hr : Reg (a * a)) (hW : IsExpLieAlgebra P W)
    (hWT : squareTorusLie a ≤ W) (hstar : ∀ X ∈ W, star X ∈ W)
    [MeasurableSpace ↥P] [BorelSpace ↥P] [MeasurableSpace ↥(squareTorus a)] [BorelSpace ↥(squareTorus a)]
    (μ : Measure P) [μ.IsHaarMeasure] (dt : Measure T) [dt.IsHaarMeasure]
    (f : P → ℂ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (hs : ∀ g : P, f g ≠ 0 → ∃ t : T, Reg (t.val * t.val) ∧
      IsTwistedConjugate P (κ).inverseUnits t.val g.val) :
    let h := isExpLieAlgebra_liftToExtension (hP := hP) hW
    (dt univ).toReal • (∫ g, f g ∂μ) =
      ∫ t : T, (|(translatedOperator h (⟨t.val, hTP t.2⟩ : P)).charpoly.coeff
          (Module.finrank ℝ (squareTorusLie a))| /
        (Nat.card {s : T // IsTwistedConjugate P (κ).inverseUnits s.val t.val} : ℝ)) •
        (∫ x, f (orbitP (hP := hP) hTP t x) ∂μ) ∂dt := by
  let h := isExpLieAlgebra_liftToExtension (hP := hP) hW
  let Wext := torusLieInExtension a W
  let hH := isAbelianLieSubgroup_torusInExtension P hP ha hr hTP hWT h
  let S := regularOdd (hP := hP) hTP
  let Φ := conjOrbitMap H hH.mul_comm
  let Z := (univ : Set (LeftQuotient H)) ×ˢ S
  let eT : T := ⟨a, self_mem_squareTorus ha⟩
  let seed : H := ot eT
  let : LocallyCompactSpace P := hW.locallyCompactSpace
  let : SecondCountableTopology P := secondCountableTopology_subgroup P
  let : LocallyCompactSpace E := h.locallyCompactSpace
  let : SecondCountableTopology E := secondCountableTopology_subgroup E
  let : CompactSpace T := isCompact_iff_compactSpace.mp (squareTorus_isCompact ha hr)
  let : SecondCountableTopology T := secondCountableTopology_subgroup T
  let : CompactSpace H := isCompact_iff_compactSpace.mp (torusInExtension_isCompact P hP ha hr hTP)
  let : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology (H : Set E))
  let : MeasurableSpace E := borel _
  let : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace H := borel _
  let : BorelSpace H := ⟨rfl⟩
  let : MeasurableSpace (LeftQuotient H) := borel _
  let : BorelSpace (LeftQuotient H) := ⟨rfl⟩
  let : LocallyCompactSpace (LeftQuotient H) := leftQuotient_locallyCompactSpace H
  let : SecondCountableTopology (LeftQuotient H) := (leftQuotient_isOpenQuotientMap H).secondCountableTopology
  have hHc : IsClosed (H : Set E) := torusInExtension_isClosed P hP ha hr
  let : T2Space (LeftQuotient H) := leftQuotient_t2Space H hHc
  let μE : Measure E := haar
  let μH : Measure H := haar
  let : μE.IsMulRightInvariant := isMulRightInvariant_extension h μE hstar
  let : μH.IsMulRightInvariant := isMulRightInvariant_abelian μH (fun x y =>
    Subtype.ext (hH.mul_comm x.val x.2 y.val y.2))
  let μP : Measure P := μE.comap ee
  let μT : Measure T := μH.comap et
  let : μP.IsHaarMeasure := IsHaarMeasure.comap (mH := inferInstance) μE (isOpenEmbedding_evenIn P hP)
  let : μT.IsHaarMeasure := IsHaarMeasure.comap (mH := inferInstance) μH (isOpenEmbedding_evenT hTP)
  obtain ⟨ν, hν⟩ := compatibleMeasureExists H hHc μE μH
  let : ν.Regular := hν.regular
  have hReg (u : H) (hu : u ∈ S) : h.weylDenominator Wext u.val ≠ 0 := by
    obtain ⟨t, ht, rfl⟩ := hu
    exact (weylDenominator_oddT_eq_abs_coeff h ha hr hTP hWT t ht).2
  have hC := regularOdd_centralizer (hP := hP) hTP ha hr
  have hN := regularOdd_mem_of_normalizer (hP := hP) hTP hr
  have hseed : seed ∈ S := ⟨eT, hr, rfl⟩
  have hCompact := isCompact_seedFibre (hP := hP) hTP hKP ha hr
  let d := Nat.card (OrbitFibre hH.mul_comm S seed.val)
  have hd : 0 < d := by
    apply Nat.card_pos_iff.mpr
    refine ⟨⟨⟨(leftQuotientMap H 1, seed), hseed, by rw [conjOrbitMap_mk, inv_one, one_mul, mul_one]⟩⟩, ?_⟩
    exact finite_of_isCompact_regularFibre h μE μH hH ν hHc hν hReg hCompact
  have hCard_at (u : H) (hu : u ∈ S) : Nat.card (OrbitFibre hH.mul_comm S u.val) = d := by
    let e := orbitFibreEquiv_normalizer hH.mul_comm S hC hN u hu
    let e₀ := orbitFibreEquiv_normalizer hH.mul_comm S hC hN seed hseed
    exact Nat.card_congr (e.trans e₀.symm)
  have hCard (y : E) (hy : y ∈ Φ '' Z) : Nat.card (OrbitFibre hH.mul_comm S y) = d := by
    rcases hy with ⟨⟨q, u⟩, hu, rfl⟩
    obtain ⟨g, rfl⟩ := (leftQuotient_isOpenQuotientMap H).surjective q
    change Nat.card (OrbitFibre hH.mul_comm S (conjOrbitMap H hH.mul_comm (leftQuotientMap H g, u))) = d
    rw [conjOrbitMap_mk, ← Nat.card_congr (orbitFibreEquiv_conjugate hH.mul_comm S u.val g)]
    exact hCard_at u hu.2
  have hCount (t : T) (ht : Reg (t.val * t.val)) :
      Nat.card {s : T // IsTwistedConjugate P (κ).inverseUnits s.val t.val} = d := by
    let e := regularOddParameterEquiv (hP := hP) hTP t ht hr
    let e' := orbitFibreEquiv_parameters hH.mul_comm S hC (ot t).val
    exact (Nat.card_congr (e.trans e'.symm)).trans (hCard_at _ ⟨t, ht, rfl⟩)
  let F : E → ℂ := extendOdd (hP := hP) f
  have hF0 (z : E) (hz : z ∉ Φ '' Z) : F z = 0 := by
    rcases even_or_odd P hP z with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact extendOdd_evenIn f y
    · rw [show F (oo y) = f y from extendOdd_oddIn f y]
      by_contra hy
      obtain ⟨t, ht, x, hx, he⟩ := hs y hy
      apply hz
      refine ⟨(leftQuotientMap H (ee ⟨x, hx⟩), ot t), ⟨trivial, ⟨t, ht, rfl⟩⟩, ?_⟩
      change conjOrbitMap H hH.mul_comm (leftQuotientMap H (ee ⟨x, hx⟩), ot t) = oo y
      rw [conjOrbitMap_mk, oddT_val, evenIn_conj_oddIn]
      exact congrArg (oo) (Subtype.ext he)
  have hOrbit (u : H) (hu : u ∈ S) : HasCompactSupport (fun x : E => F (x⁻¹ * u.val * x)) := by
    rcases hu with ⟨t, ht, rfl⟩
    exact hasCompactSupport_extendOdd_conj (hP := hP) hTP hW.isClosed hr hfc ht
  have hIntegral := integral_conjOrbit_on_open h μE μH hH ν hHc hν (isOpen_regularOdd (hP := hP) hTP)
    hReg hd (fun y hy => by
      rw [← hCard y hy]
      exact Nat.card_congr
        { toFun := fun z => ⟨z.val, z.2.1.2, z.2.2⟩
          invFun := fun z => ⟨z.val, ⟨trivial, z.2.1⟩, z.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl })
    F (continuous_extendOdd (hP := hP) hf) (hasCompactSupport_extendOdd (hP := hP) hfc) hF0 hOrbit
  let R : Set T := {t | Reg (t.val * t.val)}
  let w (t : T) := (translatedOperator h (⟨t.val, hTP t.2⟩ : P)).charpoly.coeff
      (Module.finrank ℝ (squareTorusLie a))
  have hRight : (∫ u in S, |h.weylDenominator Wext (u : E)| •
        (∫ x, F (x⁻¹ * (u : E) * x) ∂μE) ∂μH) =
      (2 : ℝ) • ∫ t in R, |w t| • (∫ x, f (orbitP (hP := hP) hTP t x) ∂μP) ∂μT := by
    let g : H → ℂ := fun u => |h.weylDenominator Wext (u : E)| • (∫ x, F (x⁻¹ * (u : E) * x) ∂μE)
    let i := (isOpenEmbedding_oddT hTP).measurableEmbedding
    have hRange : S ⊆ Set.range ot := image_subset_range _ _
    have hPre : ot ⁻¹' S = R := i.injective.preimage_image _
    change ∫ u, g u ∂(μH.restrict S) = _
    rw [← Measure.restrict_restrict_of_subset hRange, ← map_comap_evenT_oddT hTP μH,
      i.restrict_map, hPre, i.integral_map, ← integral_smul]
    refine setIntegral_congr_fun ((isOpen_regular n).preimage
      (continuous_subtype_val.mul continuous_subtype_val)).measurableSet fun t ht => ?_
    change |h.weylDenominator Wext (ot t).val| •
      (∫ x, extendOdd f (x⁻¹ * (ot t).val * x) ∂μE) = _
    rw [(weylDenominator_oddT_eq_abs_coeff h ha hr hTP hWT t ht).1,
      integral_extendOdd_conj hTP μE hW.isClosed hr hf hfc ht, smul_comm |w t|]
  rw [hRight, integral_extendOdd μE f, measureReal_univ_torusInExtension hTP μH] at hIntegral
  have hInt : (μT univ).toReal • ((d : ℝ) • ∫ y, f y ∂μP) =
      ∫ t in R, |w t| • (∫ x, f (orbitP (hP := hP) hTP t x) ∂μP) ∂μT := by
    rw [mul_smul] at hIntegral
    exact smul_right_injective ℂ (two_ne_zero : (2 : ℝ) ≠ 0) hIntegral
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hForm : (μT univ).toReal • (∫ y, f y ∂μP) =
      ∫ t : T, (|w t| / (Nat.card {s : T // IsTwistedConjugate P (κ).inverseUnits s.val t.val} : ℝ)) •
        (∫ x, f (orbitP (hP := hP) hTP t x) ∂μP) ∂μT := by
    have hscale : (μT univ).toReal • (∫ y, f y ∂μP) =
        (d : ℝ)⁻¹ • ((μT univ).toReal • ((d : ℝ) • ∫ y, f y ∂μP)) := by
      rw [← smul_comm (d : ℝ) (μT univ).toReal, smul_smul, inv_mul_cancel₀ hd0, one_smul]
    rw [hscale, hInt, ← integral_smul]
    have hzero (t : T) (ht : t ∉ R) (x : P) : f (orbitP (hP := hP) hTP t x) = 0 := by
      by_contra hfx
      obtain ⟨s, hsreg, hconj⟩ := hs (orbitP (hP := hP) hTP t x) hfx
      have htconj := isRegular_twistedNorm_of_isTwistedConjugate
        (show IsTwistedConjugate P (κ).inverseUnits t.val (orbitP (hP := hP) hTP t x).val from ⟨x.val, x.2, rfl⟩)
      have hsconj := isRegular_twistedNorm_of_isTwistedConjugate hconj
      apply ht
      change Reg (t.val * t.val)
      rw [← compactTwistedNorm_eq_sq (mem_squareTorus.mp t.2).1, ← htconj, hsconj,
        compactTwistedNorm_eq_sq (mem_squareTorus.mp s.2).1]
      exact hsreg
    let b : T → ℂ := fun t =>
      (|w t| / (Nat.card {s : T // IsTwistedConjugate P (κ).inverseUnits s.val t.val} : ℝ)) •
        (∫ x, f (orbitP (hP := hP) hTP t x) ∂μP)
    have hb (t : T) (ht : t ∉ R) : b t = 0 := by simp [b, hzero t ht]
    change _ = ∫ t, b t ∂μT
    conv_rhs => rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hb]
    have hR : MeasurableSet R := ((isOpen_regular n).preimage
      (continuous_subtype_val.mul continuous_subtype_val)).measurableSet
    refine setIntegral_congr_fun hR fun t ht => ?_
    dsimp only [b]
    rw [hCount t ht, smul_smul, div_eq_mul_inv, mul_comm (d : ℝ)⁻¹]
  let c := haarScalarFactor μ μP
  let b := haarScalarFactor dt μT
  have hμ : μ = c • μP := isMulLeftInvariant_eq_smul μ μP
  have hdt : dt = b • μT := isMulLeftInvariant_eq_smul dt μT
  change (dt univ).toReal • (∫ g, f g ∂μ) = _
  rw [hμ, hdt]
  have hb : ((b • μT) univ).toReal = (b : ℝ) * (μT univ).toReal := by
    change ((b : ℝ≥0∞) * μT univ).toReal = _
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
  rw [hb]
  simp_rw [integral_smul_nnreal_measure]
  change ((b : ℝ) * (μT univ).toReal) • ((c : ℝ) • (∫ g, f g ∂μP)) =
    (b : ℝ) • ∫ t : T,
      (|w t| / (Nat.card {s : T // IsTwistedConjugate P (κ).inverseUnits s.val t.val} : ℝ)) •
        ((c : ℝ) • ∫ x, f (orbitP (hP := hP) hTP t x) ∂μP) ∂μT
  rw [mul_smul, smul_comm (μT univ).toReal (c : ℝ)]
  simp_rw [smul_comm (_ / _) (c : ℝ), integral_smul]
  rw [hForm]

end Langlands.RealReductive.TwistedWeyl
