import Langlands.Global.AdelicStandardParabolicIwasawa
import Langlands.Global.AdelicSplitCenterHaar
import Langlands.Global.AdelicPositiveDecompositionProof
import Langlands.Global.AdelicSquareIntegrableInducedForms
import Langlands.Global.AdelicLeadingCuspidalComponents
import Langlands.Global.AdelicSiegelHalfModulus

/-! # The Iwasawa Levi mass of a split-component equivariant function on the norm-one Levi

For `φ` with `φ(a g) = δ_P(a)^{1/2} φ(g)` on the split component `A_M` of `M = M_J`
(`IsSplitComponentEquivariant`), the weight `δ_P(m)⁻¹ |φ(ι(m) k)|²` is left `A_M`-invariant
(`leviModulus_inv_mul_enorm_sq_splitComponent_mul`, from `norm_sq_halfModulus_levi`:
`|δ_P^{1/2}|² = δ_P`). Through the decomposition `M(𝔸) = A_M × M(𝔸)¹` of Haar measure,
`exists_leviMass_le_normOneMass` bounds its integral over a compact `x E ⊆ M(𝔸)` by a constant
times the integral of `|φ(ι(x n) k)|²` over one compact `E₁ ⊆ M(𝔸)¹`.
`SplitEquivariantNormOneLeviMassStatement` is the statement form, proved by
`splitEquivariantNormOneLeviMass`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal ENNReal

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open Langlands.GroupScheme AdelicGroupPoints PositiveRealTorus

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)

local notation "A" => AdelicGroupPoints F G
local notation "A_M" => AdelicGroupPoints F (fam.M J)
local notation "M₁" => normOneSubgroup F (fam.M J)
local notation "ι" => map F (fam.M J) G (fam.l J ≫ fam.p J)

/-- The squared absolute value of the half modulus `δ_P^{1/2}` at a Levi point is the Levi
modulus `δ_P`. -/
theorem norm_sq_halfModulus_levi (m : A_M) :
    ‖fam.halfModulus J (map F (fam.M J) (fam.P J) (fam.l J) m)‖ ^ 2 =
      (fam.leviModulus J m : ℝ) := by
  have hP := fam.isRepresentedBy_parabolic J
  have hU := fam.isRepresentedBy_unipotent J
  have : Smooth G.X.hom := fam.connectedReductive.smooth
  have := isAffine_unipotent F hU
  have := locallyOfFiniteType_unipotent F hU
  have hconn : ConnectedSpace (fam.P J).X.left :=
    ((dynamicConnected F G (fam.definingCocharacter J) (fam.P J) (fam.p J)).2
      fam.connectedReductive.connectedSpace).1 hP
  rw [fam.halfModulus_eq_sqrt_modularCharacter J hconn, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (NNReal.coe_nonneg _)]
  have h := (adelicParabolicModulus F G fam.connectedReductive (fam.definingCocharacter J)
    (fam.P J) (fam.U J) (fam.p J) (fam.iU J ≫ fam.p J) hP hU _
    (Lie.finiteCoordinates (fam.U J))).2 (map F (fam.M J) (fam.P J) (fam.l J) m)
  unfold leviModulus
  rw [h]

/-- For a split-component equivariant `φ`, the weighted square `δ_P(m)⁻¹ |φ(ι(m) k)|²` is
invariant under left translation of `m` by the canonical split-centre subgroup `A_M`. -/
theorem leviModulus_inv_mul_enorm_sq_splitComponent_mul {φ : A → ℂ}
    (hφ : IsSplitComponentEquivariant (fam.p J) (fam.l J) φ) {b : A_M}
    (hb : b ∈ RestrictionSplitCentre.canonicalSubgroup F (fam.M J)) (m : A_M) (k : A) :
    ((fam.leviModulus J (b * m) : ℝ≥0∞))⁻¹ * ‖φ (ι (b * m) * k)‖ₑ ^ 2 =
      ((fam.leviModulus J m : ℝ≥0∞))⁻¹ * ‖φ (ι m * k)‖ₑ ^ 2 := by
  have hι : ι b = map F (fam.P J) G (fam.p J) (map F (fam.M J) (fam.P J) (fam.l J) b) :=
    map_comp_apply_of_hom (fam.l J) b
  have hval : φ (ι (b * m) * k) =
      fam.halfModulus J (map F (fam.M J) (fam.P J) (fam.l J) b) * φ (ι m * k) := by
    rw [map_mul, mul_assoc, hι]
    exact hφ b hb _
  have hsq : ‖φ (ι (b * m) * k)‖ₑ ^ 2 =
      (fam.leviModulus J b : ℝ≥0∞) * ‖φ (ι m * k)‖ₑ ^ 2 := by
    rw [hval, enorm_mul, mul_pow]
    congr 1
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), fam.norm_sq_halfModulus_levi J b,
      ENNReal.ofReal_coe_nnreal]
  have hb0 : (fam.leviModulus J b : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (fam.leviModulus_pos J b).ne'
  have hm0 : (fam.leviModulus J m : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (fam.leviModulus_pos J m).ne'
  rw [hsq, fam.leviModulus_mul J, ENNReal.coe_mul,
    ENNReal.mul_inv (Or.inl hb0) (Or.inl ENNReal.coe_ne_top), mul_comm (_ : ℝ≥0∞)⁻¹ _,
    mul_assoc, ← mul_assoc ((fam.leviModulus J b : ℝ≥0∞))⁻¹,
    ENNReal.inv_mul_cancel hb0 ENNReal.coe_ne_top, one_mul]

set_option maxHeartbeats 1000000 in
/-- The Iwasawa Levi mass of a split-component equivariant `φ` over a compact `E ⊆ M_J(𝔸)` is
bounded by its mass over one compact `E₁ ⊆ M_J(𝔸)¹` for Haar measure on the norm-one Levi,
uniformly in `φ`, the norm-one point `x` and `k`. -/
theorem exists_leviMass_le_normOneMass {E : Set A_M} (hE : IsCompact E) :
    ∃ (E₁ : Set M₁) (C : ℝ≥0), IsCompact E₁ ∧
      ∀ φ : A → ℂ, Continuous φ → IsSplitComponentEquivariant (fam.p J) (fam.l J) φ →
      ∀ x ∈ normOneSubgroup F (fam.M J), ∀ k : A,
        ∫⁻ e in E, ((fam.leviModulus J e : ℝ≥0∞))⁻¹ * ‖φ (ι (x * e) * k)‖ₑ ^ 2
            ∂(Measure.haar : Measure A_M) ≤
          (C : ℝ≥0∞) * ∫⁻ n in E₁, ‖φ (ι (x * (n : A_M)) * k)‖ₑ ^ 2
            ∂(Measure.haar : Measure M₁) := by
  classical
  have hM : IsConnectedReductive (fam.M J) := (fam.isCompatible J).levi.isConnectedReductive
  have hs : IsSplitComponent (fam.a J) := (fam.isCompatible J).splitComponent
  have hinj : Function.Injective (characterRestrict (fam.a J)) :=
    characterRestrict_injective_of_centralSplitTorusCharacter centralSplitTorusCharacter hM hs
  let : (characterRestrict (fam.a J)).range.FiniteIndex :=
    characterRestrictionFiniteIndexStatement F (fam.M J) hM (fam.A J) (fam.a J) hs
  let I : Type := hs.1.1.1.choose
  let : Finite I := hs.1.1.1.choose_spec.choose
  let : Fintype I := Fintype.ofFinite I
  let e : (fam.A J).toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I :=
    hs.1.1.1.choose_spec.choose_spec.some
  have hc : IsCentral (fam.a J) := hs.1.2
  let D := normOneDecomposition F (fam.M J) (fam.A J) (fam.a J) hinj I e
  let μP := normalizedPositiveHaarMeasure F (fam.M J) (fam.A J) (fam.a J) hinj I e hc
  have : μP.IsHaarMeasure :=
    normalizedPositiveHaarMeasure_isHaarMeasure F (fam.M J) (fam.A J) (fam.a J) hinj I e hc
  have : SigmaFinite μP :=
    normalizedPositiveHaarMeasure_sigmaFinite F (fam.M J) (fam.A J) (fam.a J) hinj I e hc
  have hMP := measurePreserving_normOneDecomposition F (fam.M J) (fam.A J) (fam.a J) hinj I e hc
  have : T2Space (intrinsicSubgroup F (fam.A J)) :=
    T2Space.of_injective_continuous (f := fun a => D (a, 1))
      (fun a b h => congrArg Prod.fst (D.injective h)) (D.continuous.comp (by fun_prop))
  -- the coordinate projections of `E`
  have hE' : IsCompact (D.symm '' E) := hE.image D.symm.continuous
  let ET : Set (intrinsicSubgroup F (fam.A J)) := Prod.fst '' (D.symm '' E)
  let E₁ : Set M₁ := Prod.snd '' (D.symm '' E)
  have hET : IsCompact ET := hE'.image continuous_fst
  have hE₁ : IsCompact E₁ := hE'.image continuous_snd
  refine ⟨E₁, (μP ET).toNNReal, hE₁, fun φ hφ hφA x hx k => ?_⟩
  -- the weighted square and its invariance under the positive split component
  let W : A_M → ℝ≥0∞ := fun m => ((fam.leviModulus J m : ℝ≥0∞))⁻¹ * ‖φ (ι m * k)‖ₑ ^ 2
  have hWc : Measurable W := by
    refine Measurable.mul ?_ ?_
    · exact (ENNReal.continuous_coe.comp (fam.continuous_leviModulus J)).measurable.inv
    · exact (hφ.comp ((map F (fam.M J) G (fam.l J ≫ fam.p J)).continuous.mul
        continuous_const)).measurable.enorm.pow_const 2
  have hpos : ∀ a : intrinsicSubgroup F (fam.A J),
      positivePointMap F (fam.M J) (fam.A J) (fam.a J) a ∈
        RestrictionSplitCentre.canonicalSubgroup F (fam.M J) := by
    intro a
    rw [← RestrictionSplitCentre.imageSubgroup_eq_canonicalSubgroup hs]
    exact ⟨a.val, a.property, rfl⟩
  have hD : ∀ p : intrinsicSubgroup F (fam.A J) × M₁,
      D p = positivePointMap F (fam.M J) (fam.A J) (fam.a J) p.1 * p.2 := fun p =>
    normOneDecomposition_apply F (fam.M J) (fam.A J) (fam.a J) hinj I e p
  have hWD : ∀ p : intrinsicSubgroup F (fam.A J) × M₁,
      W (x * D p) = W (x * (p.2 : A_M)) := by
    rintro ⟨a, n⟩
    rw [hD, ← mul_assoc, ← (positivePointMap_commute F (fam.M J) (fam.A J) (fam.a J) hc a x).eq,
      mul_assoc]
    exact fam.leviModulus_inv_mul_enorm_sq_splitComponent_mul J hφA (hpos a) _ k
  have hW1 : ∀ n : M₁, W (x * (n : A_M)) = ‖φ (ι (x * (n : A_M)) * k)‖ₑ ^ 2 := by
    intro n
    have h1 : fam.leviModulus J (x * (n : A_M)) = 1 :=
      fam.leviModulus_eq_one_of_mem_normOne J
        ((normOneSubgroup F (fam.M J)).mul_mem hx n.property)
    simp only [W, h1, ENNReal.coe_one, inv_one, one_mul]
  -- transport to the product coordinates
  have hindic : ∀ p : intrinsicSubgroup F (fam.A J) × M₁,
      E.indicator (fun m => W (x * m)) (D p) ≤
        ET.indicator 1 p.1 * E₁.indicator (fun n : M₁ => W (x * (n : A_M))) p.2 := by
    intro p
    by_cases hp : D p ∈ E
    · have hmem : p ∈ D.symm '' E := ⟨D p, hp, D.symm_apply_apply p⟩
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem (show p.1 ∈ ET from ⟨p, hmem, rfl⟩),
        Set.indicator_of_mem (show p.2 ∈ E₁ from ⟨p, hmem, rfl⟩), Pi.one_apply, one_mul, hWD p]
    · rw [Set.indicator_of_notMem hp]
      exact bot_le
  calc ∫⁻ e in E, ((fam.leviModulus J e : ℝ≥0∞))⁻¹ * ‖φ (ι (x * e) * k)‖ₑ ^ 2
          ∂(Measure.haar : Measure A_M)
      = ∫⁻ e in E, W (x * e) ∂(Measure.haar : Measure A_M) :=
        setLIntegral_congr_fun hE.measurableSet (fun e _ => by
          simp only [W, fam.leviModulus_mul_normOne J hx e])
    _ = ∫⁻ m, E.indicator (fun m => W (x * m)) m ∂(Measure.haar : Measure A_M) :=
        (lintegral_indicator (f := fun m => W (x * m)) hE.measurableSet).symm
    _ = ∫⁻ p, E.indicator (fun m => W (x * m)) (D p)
          ∂(μP.prod (Measure.haar : Measure M₁)) :=
        (hMP.lintegral_comp_emb D.measurableEmbedding _).symm
    _ ≤ ∫⁻ p, ET.indicator 1 p.1 * E₁.indicator (fun n : M₁ => W (x * (n : A_M))) p.2
          ∂(μP.prod (Measure.haar : Measure M₁)) := lintegral_mono hindic
    _ = (∫⁻ a, ET.indicator 1 a ∂μP) *
          ∫⁻ n, E₁.indicator (fun n : M₁ => W (x * (n : A_M))) n
            ∂(Measure.haar : Measure M₁) := by
        refine lintegral_prod_mul ?_ ?_
        · exact (measurable_one.indicator hET.measurableSet).aemeasurable
        · exact ((hWc.comp (measurable_const.mul measurable_subtype_coe)).indicator
            hE₁.measurableSet).aemeasurable
    _ = μP ET * ∫⁻ n in E₁, ‖φ (ι (x * (n : A_M)) * k)‖ₑ ^ 2
          ∂(Measure.haar : Measure M₁) := by
        rw [lintegral_indicator_one hET.measurableSet, lintegral_indicator hE₁.measurableSet]
        congr 1
        exact setLIntegral_congr_fun hE₁.measurableSet (fun n _ => hW1 n)
    _ = _ := by
        rw [ENNReal.coe_toNNReal hET.measure_lt_top.ne]

end Langlands.Global.StandardParabolicFamily

namespace Langlands.Global

open Langlands.GroupScheme AdelicGroupPoints

/-- **The Levi mass on the norm-one Levi.** For a compatible standard parabolic family of a
connected reductive group over a number field, a standard index `J` and a compact
`E ⊆ M_J(𝔸)`, there are a compact `E₁ ⊆ M_J(𝔸)¹` and `C ≥ 0` such that for every continuous
split-component equivariant `φ : G(𝔸) → ℂ`, every `x ∈ M_J(𝔸)¹` and every `k ∈ G(𝔸)`,
`∫_E δ_P(e)⁻¹ |φ(ι(x e) k)|² de ≤ C ∫_{E₁} |φ(ι(x n) k)|² dn`, for Mathlib's Haar measures on
`M_J(𝔸)` and on the norm-one subgroup `M_J(𝔸)¹`. -/
def SplitEquivariantNormOneLeviMassStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
    (E : Set (AdelicGroupPoints F (fam.M J))), IsCompact E →
    ∃ (E₁ : Set (normOneSubgroup F (fam.M J))) (C : ℝ≥0), IsCompact E₁ ∧
      ∀ φ : AdelicGroupPoints F G → ℂ, Continuous φ →
        IsSplitComponentEquivariant (fam.p J) (fam.l J) φ →
      ∀ x ∈ normOneSubgroup F (fam.M J), ∀ k : AdelicGroupPoints F G,
        ∫⁻ e in E, ((fam.leviModulus J e : ℝ≥0∞))⁻¹ *
            ‖φ (map F (fam.M J) G (fam.l J ≫ fam.p J) (x * e) * k)‖ₑ ^ 2
            ∂(Measure.haar : Measure (AdelicGroupPoints F (fam.M J))) ≤
          (C : ℝ≥0∞) * ∫⁻ n in E₁,
            ‖φ (map F (fam.M J) G (fam.l J ≫ fam.p J) (x * (n : AdelicGroupPoints F (fam.M J))) *
              k)‖ₑ ^ 2 ∂(Measure.haar : Measure (normOneSubgroup F (fam.M J)))

theorem splitEquivariantNormOneLeviMass : SplitEquivariantNormOneLeviMassStatement := by
  intro F _ _ G _ _ _ fam J E hE
  exact fam.exists_leviMass_le_normOneMass J hE

end Langlands.Global
