import Langlands.Global.AdelicNormOneSiegelDominatedIntegrabilityProof
import Langlands.Global.RelativeRootChamberLog
import Langlands.Global.AdelicSiegelRationalConjugateCountingProof
import Langlands.Global.AdelicWeakConstantTermChamberExtrapolation
import Langlands.Global.LeftCosetSupportMeasure

/-! # Local mass of square-integrable data along a Siegel ray -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter Topology
open scoped CategoryTheory.MonObj ENNReal NNReal Pointwise

set_option autoImplicit false

namespace Langlands.Global.AdelicSiegelFactors

open Langlands.GroupScheme AdelicGroupPoints PositiveRealTorus RepresentationGrowth

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} {j : T₀ ⟶ T}
  {N : ℕ} (rho : MatrixRepresentation G (Fin N))

local notation "A" => AdelicGroupPoints F G
local notation "A₁" => normOneSubgroup F G
local notation "Γ₁" => rationalNormOneSubgroup F G
local notation "Q₁" => NormOneRationalQuotient F G
local notation "μ₁" => normOneRationalQuotientHaarMeasure F G
local notation "Torus" => intrinsicSubgroup F T₀
local notation "aG" => positiveMap F G T i T₀ j
local notation "δ" => siegelModulus F G T i ν T₀ j
local notation "chamber" => weakSimpleRootChamber F T₀ T j G i ν
local notation "H" => adelicHeight F G rho
local notation "σ" => adelicLogHeight F G rho
local notation "τ" => (fun q : Q₁ => rationalLogHeight F G rho (normOneQuotientInclusion F G q))

omit [LocallyOfFiniteType G.X.hom] in
/-- The logarithmic height of a pure torus point is bounded by the quotient height
of any of its compact right translates plus one additive constant. -/
private theorem exists_torusHeight_sub_le_quotientHeight
    (hsetup : IsSiegelAlgebraicSetup F G T i ν T₀ j) (hN : 0 < N)
    (S : Set A₁) (hS : IsCompact S) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (a : Torus) (s : A₁), s ∈ S →
      σ (aG a) - Real.log L ≤
        τ (LeftCosetSpace.mk Γ₁ (hsetup.positiveNormOneMap F G T i ν T₀ j a * s)) := by
  obtain ⟨_, _, _, _, _, _, _, ⟨_, _, _, _, hT₀, _⟩, _⟩ := id hsetup
  obtain ⟨B, hB, hmin⟩ := exists_adelicHeight_map_le_rational_mul F G rho hN T₀
    hT₀.isSplitSubtorus.1 (CommGroupScheme.groupHom j ≫ i)
  obtain ⟨E, hE⟩ := (hS.image ((continuous_adelicHeight F G rho hN).comp
    continuous_subtype_val.inv)).bddAbove
  let B' := max 1 B
  let E' := max 1 E
  refine ⟨B' * E', one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro a s hs
  change _ ≤ rationalLogHeight F G rho (normOneQuotientInclusion F G (LeftCosetSpace.mk Γ₁ _))
  rw [normOneQuotientInclusion_mk, Subgroup.coe_mul, IsSiegelAlgebraicSetup.positiveNormOneMap_val]
  apply adelicLogHeight_sub_log_le_rationalLogHeight rho hN
    (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
  intro q hq
  change H (aG a) ≤ B' * E' * H (q * (LeftCosetSpace.mk (rationalSubgroup F G) (aG a * s.val)).out)
  obtain ⟨d, hd, hout⟩ := out_mk_eq_rational_mul (F := F) (G := G) (aG a * s.val)
  obtain ⟨u, hu⟩ := (rationalSubgroup F G).mul_mem hq hd
  rw [hout, ← mul_assoc, ← hu, ← mul_assoc]
  have hfirst : H (aG a) ≤ B' * H (rational F G u * aG a) :=
    (hmin a u).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (zero_le_one.trans (one_le_adelicHeight F G rho hN _)))
  have hsecond : H (rational F G u * aG a) ≤ H (rational F G u * aG a * s.val) * E' := by
    have h := adelicHeight_mul_le F G rho hN (rational F G u * aG a * s.val) s.val⁻¹
    rw [mul_inv_cancel_right] at h
    exact h.trans (mul_le_mul_of_nonneg_left ((hE ⟨s, hs, rfl⟩).trans (le_max_right _ _))
      (zero_le_one.trans (one_le_adelicHeight F G rho hN _)))
  exact hfirst.trans ((mul_le_mul_of_nonneg_left hsecond (zero_le_one.trans (le_max_left _ _))).trans_eq (by ring))

set_option maxHeartbeats 1200000 in
/-- The Haar integral over a torus translate of a compact set is bounded by
its quotient integral on any measurable region containing its image, with folding
multiplicity at most a constant times the Siegel modulus. The constant is uniform
in the torus point and the density. -/
theorem exists_lintegral_torus_mul_le_siegelModulus
    (hsetup : IsSiegelAlgebraicSetup F G T i ν T₀ j) (hG : IsConnectedReductive G)
    (t : ℝ≥0ˣ) {S : Set A₁} (hS : IsCompact S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (a : Torus), a ∈ chamber t →
      ∀ (f : A₁ → ℝ≥0∞), Measurable f → (∀ q ∈ Γ₁, ∀ x, f (q * x) = f x) →
      ∀ Q : Set Q₁, MeasurableSet Q →
        LeftCosetSpace.mk Γ₁ '' ((fun s : A₁ =>
          hsetup.positiveNormOneMap F G T i ν T₀ j a * s) '' S) ⊆ Q →
        (∫⁻ s in S, f (hsetup.positiveNormOneMap F G T i ν T₀ j a * s)
          ∂(Measure.haar : Measure A₁)) ≤
          ENNReal.ofReal (B * δ a) * ∫⁻ q in Q, f q.out ∂μ₁ := by
  classical
  let C : CompactFactors F G (Standard.unipotentScheme i ν ∅) (Standard.leviScheme i ν ∅) :=
    ⟨{1}, {1}, isCompact_singleton, isCompact_singleton, ⊥, by simp⟩
  let hΓ := isDiscrete_rationalNormOneSubgroup F G
  let : Countable Γ₁ := LeftCosetSpace.countable_of_isDiscrete Γ₁ hΓ
  let haar₁ : Measure A₁ := Measure.haar
  let E : Set A := Subtype.val '' (S * S⁻¹)
  have hE : IsCompact E := (hS.mul hS.inv).image continuous_subtype_val
  obtain ⟨B, hB, hCount⟩ := siegelRationalConjugateCounting F G hG T i ν T₀ j hsetup C t {1}
    isCompact_singleton E hE
  refine ⟨B, hB, fun a ha f hf hinv Q hQ himage => ?_⟩
  let z := hsetup.positiveNormOneMap F G T i ν T₀ j a
  let fQ (q : Q₁) := f q.out
  have hfQ : Measurable fQ := LeftCosetSpace.measurable_out_of_invariant Γ₁ hf hinv
  let S' := (fun s : A₁ => z * s) '' S
  let D := (fun s : A₁ => z * s * z⁻¹) '' (S * S⁻¹)
  have hS' : IsCompact S' := hS.image (continuous_const.mul continuous_id)
  have hDiff : ∀ x ∈ S', ∀ y ∈ S', x * y⁻¹ ∈ D := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨x * y⁻¹, mul_mem_mul hx (by simpa using hy), by simp [mul_assoc]⟩
  have hFold := LeftCosetSpace.leftCosetSupportMeasure Γ₁ haar₁ (LeftCosetSpace.isFundamentalDomain Γ₁ hΓ haar₁)
    hS'.isClosed.measurableSet hQ himage hDiff
  have hpoint : IsSiegelPoint F G T i ν T₀ j C t {1} a (aG a) :=
    ⟨1, one_mem _, 1, Set.mem_singleton _, 1, Set.mem_singleton _, ha,
      1, one_mem _, 1, Set.mem_singleton _, by simp⟩
  obtain ⟨hfin, hcount⟩ := hCount a (aG a) hpoint
  have hCount' : ((((Γ₁ : Set A₁) ∩ D).encard : ℕ∞) : ℝ≥0∞) ≤ ENNReal.ofReal (B * δ a) := by
    have hm : MapsTo (Subtype.val : A₁ → A) ((Γ₁ : Set A₁) ∩ D)
        ((rationalSubgroup F G : Set A) ∩ ((fun y => aG a * y * (aG a)⁻¹) '' E)) := by
      rintro y ⟨hy, v, hv, rfl⟩
      refine ⟨(rationalNormOneSubgroupInclusion F G ⟨_, hy⟩).property, ?_⟩
      exact ⟨v.val, ⟨v, hv, rfl⟩, rfl⟩
    refine (ENat.toENNReal_mono (encard_le_encard_of_injOn hm Subtype.val_injective.injOn)).trans ?_
    rw [← Set.Finite.cast_ncard_eq hfin, ENat.toENNReal_coe]
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hcount
  have hFold' : Measure.map (LeftCosetSpace.mk Γ₁) (haar₁.restrict S') ≤
      ENNReal.ofReal (B * δ a) • Measure.restrict μ₁ Q := by
    refine hFold.trans (Measure.le_iff.mpr fun s hs => ?_)
    change (_ : ℝ≥0∞) • Measure.restrict μ₁ Q s ≤
      ENNReal.ofReal (B * δ a) • Measure.restrict μ₁ Q s
    exact mul_le_mul_left hCount' _
  calc
    (∫⁻ s in S, f (z * s) ∂haar₁) = ∫⁻ s in S', f s ∂haar₁ :=
      (measurePreserving_mul_left haar₁ z).setLIntegral_comp_emb
        (MeasurableEquiv.mulLeft z).measurableEmbedding f S
    _ = ∫⁻ q, fQ q ∂(Measure.map (LeftCosetSpace.mk Γ₁) (haar₁.restrict S')) := by
      rw [lintegral_map hfQ (LeftCosetSpace.measurable_mk _)]
      simp only [fQ, LeftCosetSpace.out_mk_of_invariant Γ₁ f hinv]
    _ ≤ ∫⁻ q, fQ q ∂(ENNReal.ofReal (B * δ a) • Measure.restrict μ₁ Q) :=
      lintegral_mono' hFold' le_rfl
    _ = ENNReal.ofReal (B * δ a) * (∫⁻ q in Q, fQ q ∂μ₁) := by
      rw [lintegral_smul_measure]
      rfl

set_option maxHeartbeats 1200000 in
/-- For a nonnegative integrable density on a norm-one rational quotient, the ambient
norm-one Haar mass on a compact translate, divided by the Siegel modulus of the
translating torus point, tends to zero along a ray with a positive simple-root logarithm. -/
def NormOneSiegelRayTailStatement (hsetup : IsSiegelAlgebraicSetup F G T i ν T₀ j) : Prop :=
    IsConnectedReductive G → 0 < N → IsClosedSubgroup rho →
    ∀ (r : Torus),
      (∀ n : ℕ, r ^ n ∈ chamber 1) →
      (∃ α : simpleRelativeRoots i ν, 0 < characterLog F T₀.toGrp r.val (j ≫ α.val)) →
    ∀ f : A₁ → ℝ≥0∞, Measurable f → (∀ q ∈ Γ₁, ∀ x, f (q * x) = f x) →
      (∫⁻ q : Q₁, f q.out ∂μ₁) < ∞ →
    ∀ S : Set A₁, IsCompact S →
      Tendsto (fun n : ℕ => (∫⁻ s in S, f (hsetup.positiveNormOneMap F G T i ν T₀ j (r ^ n) * s)
        ∂(Measure.haar : Measure A₁)) / ENNReal.ofReal (δ (r ^ n))) atTop (𝓝 0)

set_option maxHeartbeats 1200000 in
/-- Fold each translated compact set onto the high-height part of the rational quotient
and apply the sharp lattice count at its torus coordinate. -/
theorem normOneSiegelRayTail (hsetup : IsSiegelAlgebraicSetup F G T i ν T₀ j) :
    NormOneSiegelRayTailStatement rho hsetup := by
  classical
  intro hG hN hrho r hR ⟨α, hα⟩ f hf hinv hI S hS
  let C : CompactFactors F G (Standard.unipotentScheme i ν ∅) (Standard.leviScheme i ν ∅) :=
    ⟨{1}, {1}, isCompact_singleton, isCompact_singleton, ⊥, by simp⟩
  let Δ := simpleRelativeRoots i ν
  let : Fintype Δ := (hsetup.1.isSplitSubtorus.1.finite_simpleRelativeRoots i ν).fintype
  let fQ (q : Q₁) := f q.out
  have hfQ : Measurable fQ := LeftCosetSpace.measurable_out_of_invariant Γ₁ hf hinv
  let mass := Measure.withDensity μ₁ fQ
  have hmass : mass (univ : Set Q₁) < ∞ := by simpa [mass, fQ, withDensity_apply _ MeasurableSet.univ] using hI
  let tail (R : ℝ) : Set Q₁ := {q | R < τ q}
  have hτ : Measurable (τ : Q₁ → ℝ) := (measurable_rationalLogHeight rho).comp
    (continuous_normOneQuotientInclusion F G).measurable
  have htail (R : ℝ) : MeasurableSet (tail R) := measurableSet_lt measurable_const hτ
  have hTailZero : Tendsto (mass ∘ tail) atTop (𝓝 0) := by
    have hEmpty : ⋂ R : ℝ, tail R = ∅ := by
      ext q
      simp only [mem_iInter, mem_empty_iff_false, iff_false]
      exact fun h => (lt_irrefl (τ q)) (h (τ q))
    have hfin : ∃ R : ℝ, mass (tail R) ≠ ∞ :=
      ⟨0, ((measure_mono (subset_univ _)).trans_lt hmass).ne⟩
    simpa only [hEmpty, measure_empty] using
      (tendsto_measure_iInter_atTop (fun R => (htail R).nullMeasurableSet)
        (fun _ _ h _ hq => h.trans_lt hq) hfin)
  obtain ⟨L, hL, hHeight⟩ := exists_torusHeight_sub_le_quotientHeight rho hsetup hN S hS
  obtain ⟨V, hV, hRootHeight⟩ := exists_siegelRootLogSize_le_mul_adelicLogHeight hsetup rho hN hrho
    C 1 (Set.finite_singleton (1 : A))
  let e := characterLog F T₀.toGrp r.val (j ≫ α.val)
  have he : 0 < e := hα
  let R (n : ℕ) := (n : ℝ) * (e / V) - Real.log L - 1
  have hRlim : Tendsto R atTop atTop := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
      (div_pos he (zero_lt_one.trans_le hV))
    convert tendsto_atTop_add_const_right atTop (- Real.log L - 1) h using 1
    funext n
    dsimp [R]
    ring
  have hRoot (n : ℕ) : (n : ℝ) * e ≤ V * σ (aG (r ^ n)) := by
    have hn : characterLog F T₀.toGrp (r ^ n).val (j ≫ α.val) = (n : ℝ) * e := by
      change dualEval F T₀.toGrp (j ≫ α.val) (characterLog F T₀.toGrp (r ^ n).val) = _
      rw [SubgroupClass.coe_pow, characterLog_pow, map_nsmul, nsmul_eq_mul]
      rfl
    have hαle : (n : ℝ) * e ≤ siegelRootLogSize i ν j (r ^ n) := by
      rw [siegelRootLogSize, finsum_eq_sum_of_fintype]
      refine (le_abs_self _).trans ?_
      rw [← hn]
      exact (Finset.single_le_sum
        (f := fun β : Δ => |characterLog F T₀.toGrp (r ^ n).val (j ≫ β.val)|)
        (fun β _ => abs_nonneg _) (Finset.mem_univ α)).trans (le_add_of_nonneg_left zero_le_one)
    have hsize := hRootHeight (r ^ n) (hR n)
      1 (by simp [C]) 1 (by simp [C]) 1 (by simp [C]) 1 (by simp)
    exact hαle.trans (by simpa only [OneMemClass.coe_one, map_one, one_mul, mul_one] using hsize)
  obtain ⟨B, hB, hFold⟩ := exists_lintegral_torus_mul_le_siegelModulus hsetup hG 1 hS
  have hUpper : Tendsto (fun n => ENNReal.ofReal B * mass (tail (R n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ENNReal.Tendsto.const_mul (hTailZero.comp hRlim) (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper (fun _ => zero_le) (fun n => ?_)
  let a := r ^ n
  let z := hsetup.positiveNormOneMap F G T i ν T₀ j a
  let S' := (fun s : A₁ => z * s) '' S
  have himage : LeftCosetSpace.mk Γ₁ '' S' ⊆ tail (R n) := by
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    have hsHeight := hHeight a s hs
    have h : (n : ℝ) * e / V ≤ σ (aG a) :=
      (div_le_iff₀ (zero_lt_one.trans_le hV)).mpr ((hRoot n).trans_eq (mul_comm _ _))
    change R n < τ (LeftCosetSpace.mk Γ₁ (z * s))
    calc
      R n < σ (aG a) - Real.log L := by
        dsimp only [R]
        rw [← mul_div_assoc]
        linarith
      _ ≤ _ := hsHeight
  have hIntegral : (∫⁻ s in S, f (z * s) ∂(Measure.haar : Measure A₁)) ≤
      ENNReal.ofReal (B * δ a) * mass (tail (R n)) := by
    rw [withDensity_apply _ (htail _)]
    exact hFold a (hR n) f hf hinv _ (htail _) himage
  have hδ : 0 < δ a := Langlands.Global.siegelModulus_pos i ν j a
  rw [div_eq_mul_inv]
  refine (mul_le_mul_left hIntegral _).trans_eq ?_
  rw [ENNReal.ofReal_mul hB]
  calc
    _ = (ENNReal.ofReal B * mass (tail (R n))) *
        (ENNReal.ofReal (δ a) * (ENNReal.ofReal (δ a))⁻¹) := by ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr hδ)
      ENNReal.ofReal_ne_top, mul_one]

end Langlands.Global.AdelicSiegelFactors
