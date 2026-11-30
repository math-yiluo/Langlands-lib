import Langlands.Global.AdelicRelativeCorootIwasawaMeasure
import Langlands.Global.AdelicTopCorootHaarNormalization

/-! # Coroot Haar weights

For a minimal Iwasawa compact `K` and each standard index `Q`, the coroot Haar weight is the
positive scalar by which the relative coroot product measure of `Q` must be multiplied so
that the relative Iwasawa coordinate map carries it to Haar measure on `G(𝔸)¹`. These are
the weights of the regularized pairing in the truncation estimate. The module defines the
condition, proves that such weights exist, and computes the full-group weight as the inverse
of the mass ratio of the norm-one quotients of the full Levi subgroup and of `G`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints

namespace StandardParabolicFamily

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)

local notation "dg" => normOneRationalQuotientHaarMeasure F G
local notation "dm" => normOneRationalQuotientHaarMeasure F (fam.M fam.top)

/-- **Coroot Haar weights.** For every standard index `Q`, `vol Q` is the positive scalar
by which the relative coroot product measure of `Q` (normalized radical Haar, the
inverse-modulus density on the coroot coordinates of the relative split part, norm-one Levi
Haar and the probability Haar measure of `K`) must be multiplied so that the Iwasawa
coordinate map pushes it to Haar measure on `G(𝔸)¹`. -/
def IsTruncationHaarWeight (vol : StandardIndex F G fam.i fam.ν → ℝ) : Prop :=
  ∀ Q : StandardIndex F G fam.i fam.ν, 0 < vol Q ∧
    MeasurePreserving (fam.relativeCorootGroupCoordinates Q hK)
      (ENNReal.ofReal (vol Q) • fam.relativeCorootGroupMeasure Q hK)
      (Measure.haar : Measure (normOneSubgroup F G))

/-- Coroot Haar weights exist for every minimal Iwasawa compact. -/
theorem exists_isTruncationHaarWeight : ∃ vol, fam.IsTruncationHaarWeight hK vol := by
  have h (Q : StandardIndex F G fam.i fam.ν) : ∃ c : ℝ, 0 < c ∧
      MeasurePreserving (fam.relativeCorootGroupCoordinates Q hK)
        (ENNReal.ofReal c • fam.relativeCorootGroupMeasure Q hK)
        (Measure.haar : Measure (normOneSubgroup F G)) := by
    obtain ⟨_, _, _, c, hc, _, hmeas, _⟩ := fam.relativeCorootIwasawaMeasure Q hK
    refine ⟨c, by exact_mod_cast hc, ?_⟩
    rwa [ENNReal.ofReal_coe_nnreal]
  choose vol hvol using h
  exact ⟨vol, hvol⟩

/-- The full-group value of coroot Haar weights is the inverse of the mass ratio of the
norm-one quotients of the full Levi subgroup and of `G`. -/
theorem top_eq_inv_of_isTruncationHaarWeight {vol : StandardIndex F G fam.i fam.ν → ℝ}
    (hvol : fam.IsTruncationHaarWeight hK vol) (t : ℝ)
    (ht : (dm univ).toReal = t * (dg univ).toReal) : vol fam.top = t⁻¹ := by
  obtain ⟨da, -, hsf, c, -, hchart, hgroup, hshell⟩ := fam.relativeCorootIwasawaMeasure fam.top hK
  have hct : (c : ℝ) = t⁻¹ := fam.topCorootHaarNormalization hK da hsf c hchart hshell t ht
  obtain ⟨hpos, hvt⟩ := hvol fam.top
  have h1 := hvt.map_eq
  have h2 := hgroup.map_eq
  have hmeas : AEMeasurable (fam.relativeCorootGroupCoordinates fam.top hK)
      (fam.relativeCorootGroupMeasure fam.top hK) := hgroup.measurable.aemeasurable
  rw [Measure.map_smul _ hmeas] at h1 h2
  obtain ⟨K₀⟩ : Nonempty (TopologicalSpace.PositiveCompacts (normOneSubgroup F G)) := inferInstance
  let s : Set (normOneSubgroup F G) := K₀
  have hs0 : (Measure.haar : Measure (normOneSubgroup F G)) s ≠ 0 :=
    (Measure.measure_pos_of_nonempty_interior _ K₀.interior_nonempty).ne'
  have hstop : (Measure.haar : Measure (normOneSubgroup F G)) s ≠ ⊤ :=
    K₀.isCompact.measure_lt_top.ne
  have e1 := congrArg (fun m : Measure (normOneSubgroup F G) => m s) h1
  have e2 := congrArg (fun m : Measure (normOneSubgroup F G) => m s) h2
  simp only [Measure.smul_apply, smul_eq_mul] at e1 e2
  set m := Measure.map (fam.relativeCorootGroupCoordinates fam.top hK)
    (fam.relativeCorootGroupMeasure fam.top hK) s
  have hm0 : m ≠ 0 := fun h => hs0 (by rw [← e2, h, mul_zero])
  have hmtop : m ≠ ⊤ := fun h => hstop (by
    rw [← e2, h]
    refine ENNReal.mul_top ?_
    intro hc0
    rw [hc0, h, zero_mul] at e2
    exact hs0 e2.symm)
  have heq : ENNReal.ofReal (vol fam.top) = (c : ℝ≥0∞) :=
    (ENNReal.mul_left_inj hm0 hmtop).mp (e1.trans e2.symm)
  have hr := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_ofReal hpos.le, ENNReal.coe_toReal] at hr
  rw [hr, hct]

end StandardParabolicFamily

end Langlands.Global
