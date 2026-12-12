import Langlands.Representation.RealReductive.ParabolicModularCharacter
import Langlands.Representation.RealReductive.NilradicalDeterminant
import Langlands.Representation.RealReductive.LeviGroup
import Langlands.Representation.Aubert.General.Conjugation
import Langlands.Representation.RealReductive.ParabolicNilradicalExpChart

/-!
# Haar measure of the nilradical under conjugation by `Z_G(A)`

For a parabolic pair `P = M A N` of a linear real reductive group and `z ∈ Z_G(A)`, conjugation
`n ↦ z n z⁻¹` multiplies every Haar measure of the nilradical subgroup `N` by the modulus
`|det Ad(z)|_𝔫|` (`integral_nilradicalConj`). The modulus is `1` on `M = ⁰Z_G(A)`
(`integral_nilradicalConj_of_mem_zeroLeviSubgroup`, from `nilradicalDet_sq_eq_one`) and
`e^{2ρ(H)}` at `exp H` for `H ∈ 𝔞` (`integral_nilradicalConj_splitPartExp`).
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Topology
open scoped NNReal
open Langlands.LinearLieGroup

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

theorem conj_mem_nilradicalSubgroup {g : G} (hg : g ∈ P.leviSubgroup) {n : G}
    (hn : n ∈ P.nilradicalSubgroup) : g * n * g⁻¹ ∈ P.nilradicalSubgroup :=
  (centralizerRealReductive 𝔸 G R P).2.2.1 g hg n hn

/-- Conjugation `n ↦ g n g⁻¹` of the nilradical subgroup `N` by `g ∈ Z_G(A)`. -/
def nilradicalConj (g : P.leviSubgroup) : P.nilradicalSubgroup ≃ₜ* P.nilradicalSubgroup where
  toFun n := ⟨(g : G) * n * (g : G)⁻¹, P.conj_mem_nilradicalSubgroup g.2 n.2⟩
  invFun n := ⟨(g : G)⁻¹ * n * (g : G), by
    simpa only [inv_inv] using P.conj_mem_nilradicalSubgroup (P.leviSubgroup.inv_mem g.2) n.2⟩
  left_inv n := Subtype.ext (by simp [mul_assoc])
  right_inv n := Subtype.ext (by simp [mul_assoc])
  map_mul' _ _ := Subtype.ext (by simp [mul_assoc])
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] theorem coe_nilradicalConj (g : P.leviSubgroup) (n : P.nilradicalSubgroup) :
    ((P.nilradicalConj g n : P.nilradicalSubgroup) : G) = (g : G) * n * (g : G)⁻¹ :=
  rfl

/-- `toUnits` on `N`, onto its image `N_q = P.contractUnits` in `𝔸ˣ`. -/
def nilradicalToContractUnits : P.nilradicalSubgroup →* P.contractUnits where
  toFun n := ⟨R.toUnits n, P.toUnits_mem_contractUnits_of_mem_nilradicalSubgroup n.2⟩
  map_one' := Subtype.ext (map_one R.toUnits)
  map_mul' _ _ := Subtype.ext (map_mul R.toUnits _ _)

theorem isEmbedding_nilradicalToContractUnits : IsEmbedding P.nilradicalToContractUnits :=
  (R.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict _ _

theorem surjective_nilradicalToContractUnits :
    Function.Surjective P.nilradicalToContractUnits := by
  intro u
  obtain ⟨g, hg⟩ := P.contractUnits_le_range u.2
  have hgN : g ∈ P.nilradicalSubgroup := P.toUnits_mem_contractUnits_iff.mp (hg ▸ u.2)
  exact ⟨⟨g, hgN⟩, Subtype.ext hg⟩

/-- The isomorphism of topological groups between `N` and `N_q = P.contractUnits`. -/
def nilradicalUnitsEquiv : P.nilradicalSubgroup ≃ₜ* P.contractUnits :=
  { P.isEmbedding_nilradicalToContractUnits.toHomeomorphOfSurjective
      P.surjective_nilradicalToContractUnits with
    map_mul' := P.nilradicalToContractUnits.map_mul }

@[simp] theorem coe_nilradicalUnitsEquiv (n : P.nilradicalSubgroup) :
    ((P.nilradicalUnitsEquiv n : P.contractUnits) : 𝔸ˣ) = R.toUnits n :=
  rfl

theorem toUnits_mem_normalizer_contractUnits (g : P.leviSubgroup) :
    R.toUnits g ∈ Subgroup.normalizer (P.contractUnits : Set 𝔸ˣ) :=
  P.leviUnits_le_normalizer (P.toUnits_mem_leviUnits_iff.mpr g.2)

/-- `|det Ad(m)|_𝔫| = 1` for `m ∈ M`, for the conjugation action on the Lie algebra of `N_q`. -/
theorem abs_det_normalizerAdjoint (z : P.leviSubgroup) (hz : (z : G) ∈ P.zeroLeviSubgroup) :
    |((isExpLieAlgebra_of_isClosed _ P.isClosed_contractUnits).normalizerAdjoint (R.toUnits z)
      (P.toUnits_mem_normalizer_contractUnits z)).toLinearMap.det| = 1 := by
  have key : ∀ (V : Submodule ℝ 𝔸), V = P.nilradical → ∀ T : Module.End ℝ V,
      (∀ Y : V, (T Y : 𝔸) = ((R.toUnits z : 𝔸ˣ) : 𝔸) * Y * (((R.toUnits z)⁻¹ : 𝔸ˣ) : 𝔸)) →
        |LinearMap.det T| = 1 := by
    intro V hV T hT
    subst hV
    have hT' : T = P.nilradicalAd ⟨z, P.leviSubgroup_le_inducingSubgroup z.2⟩ := by
      apply LinearMap.ext
      intro Y
      apply Subtype.ext
      rw [hT, coe_nilradicalAd_apply, R.ad_apply]
    rw [hT', ← nilradicalDet_apply]
    have h2 := P.nilradicalDet_sq_eq_one ⟨z, P.leviSubgroup_le_inducingSubgroup z.2⟩ hz
    have h3 : |P.nilradicalDet ⟨z, P.leviSubgroup_le_inducingSubgroup z.2⟩| ^ 2 = 1 := by
      rw [sq_abs]
      exact h2
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).mp h3
  exact key _ P.lieSubmodule_contractUnits _ fun Y => rfl

theorem nilradicalConj_eq_transport (z : P.leviSubgroup) :
    (P.nilradicalUnitsEquiv.trans (HaarModulus.normalizerConj P.contractUnits
        ⟨R.toUnits z, P.toUnits_mem_normalizer_contractUnits z⟩)).trans
      P.nilradicalUnitsEquiv.symm = P.nilradicalConj z := by
  ext n
  apply congrArg Subtype.val
  apply P.nilradicalUnitsEquiv.injective
  apply Subtype.ext
  simp only [ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.apply_symm_apply,
    HaarModulus.normalizerConj_apply, coe_nilradicalUnitsEquiv, coe_nilradicalConj, map_mul,
    map_inv]

/-- The Haar modulus `|det Ad(z)|_𝔫|` of conjugation by `z ∈ Z_G(A)` on `N`, computed on the
Lie algebra `𝔫` of `N_q = P.contractUnits`. -/
def nilradicalModulus (z : P.leviSubgroup) : ℝ :=
  |((isExpLieAlgebra_of_isClosed _ P.isClosed_contractUnits).normalizerAdjoint (R.toUnits z)
    (P.toUnits_mem_normalizer_contractUnits z)).toLinearMap.det|

theorem nilradicalModulus_of_mem_zeroLeviSubgroup (z : P.leviSubgroup)
    (hz : (z : G) ∈ P.zeroLeviSubgroup) : P.nilradicalModulus z = 1 :=
  P.abs_det_normalizerAdjoint z hz

/-- `|det Ad(exp H)|_𝔫| = e^{2ρ(H)}` for `H ∈ 𝔞`. -/
theorem nilradicalModulus_splitPartExp (H : P.splitPart) :
    P.nilradicalModulus (P.splitPartExp H) = Real.exp (2 * P.rho H) := by
  have key : ∀ (V : Submodule ℝ 𝔸), V = P.nilradical → ∀ T : Module.End ℝ V,
      (∀ Y : V, (T Y : 𝔸) = unitConjugation (expUnit 𝔸 (H : 𝔸)) Y) →
        |LinearMap.det T| = Real.exp (2 * P.rho H) := by
    intro V hV T hT
    rw [P.det_unitConjugation_nilradical H hV T hT]
    exact abs_of_pos (Real.exp_pos _)
  refine key _ P.lieSubmodule_contractUnits _ fun Y => ?_
  show ((R.toUnits (P.splitPartExp H : G) : 𝔸ˣ) : 𝔸) * Y *
      (((R.toUnits (P.splitPartExp H : G))⁻¹ : 𝔸ˣ) : 𝔸) = unitConjugation (expUnit 𝔸 (H : 𝔸)) Y
  rw [P.coe_splitPartExp, R.toUnits_exp]
  rfl

theorem isClosed_nilradicalSubgroup : IsClosed (P.nilradicalSubgroup : Set G) := by
  convert P.isClosed_contractUnits.preimage R.isEmbedding.continuous using 1
  ext n
  exact P.toUnits_mem_contractUnits_iff.symm

variable [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]

/-- **Change of variables under conjugation on `N`**:
`∫_N f(z n z⁻¹) dn = |det Ad(z)|_𝔫|⁻¹ ∫_N f(n) dn` for `z ∈ Z_G(A)`. -/
theorem integral_nilradicalConj (μN : Measure P.nilradicalSubgroup) [μN.IsHaarMeasure]
    (z : P.leviSubgroup) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : P.nilradicalSubgroup → E) :
    ∫ n, f (P.nilradicalConj z n) ∂μN = (P.nilradicalModulus z)⁻¹ • ∫ n, f n ∂μN := by
  have := R.locallyCompactSpace
  have := R.secondCountableTopology
  have : LocallyCompactSpace P.nilradicalSubgroup :=
    P.isClosed_nilradicalSubgroup.locallyCompactSpace
  have : SecondCountableTopology P.nilradicalSubgroup :=
    TopologicalSpace.Subtype.secondCountableTopology (P.nilradicalSubgroup : Set G)
  have : TopologicalSpace.PseudoMetrizableSpace P.nilradicalSubgroup :=
    P.nilradicalExpHomeomorph.symm.isEmbedding.pseudoMetrizableSpace
  have hq := isExpLieAlgebra_of_isClosed _ P.isClosed_contractUnits
  have : LocallyCompactSpace P.contractUnits := hq.locallyCompactSpace
  let : MeasurableSpace P.contractUnits := borel _
  have : BorelSpace P.contractUnits := ⟨rfl⟩
  have hchar : (mulEquivHaarChar (P.nilradicalConj z) : ℝ) = P.nilradicalModulus z := by
    rw [← P.nilradicalConj_eq_transport z, Langlands.Aubert.General.mulEquivHaarChar_trans_symm]
    exact hq.mulEquivHaarChar_normalizerConj (R.toUnits z)
      (P.toUnits_mem_normalizer_contractUnits z)
  have hc : mulEquivHaarChar (P.nilradicalConj z) ≠ 0 :=
    (mulEquivHaarChar_pos (P.nilradicalConj z)).ne'
  have h := mulEquivHaarChar_smul_map μN (P.nilradicalConj z)
  have hmap : μN.map (P.nilradicalConj z) = (mulEquivHaarChar (P.nilradicalConj z))⁻¹ • μN := by
    conv_rhs => rw [← h]
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hemb := (P.nilradicalConj z).toHomeomorph.measurableEmbedding
  have hint : ∫ n, f (P.nilradicalConj z n) ∂μN =
      ∫ n, f n ∂(μN.map (P.nilradicalConj z)) := (hemb.integral_map f).symm
  rw [hint, hmap, integral_smul_nnreal_measure, NNReal.smul_def, NNReal.coe_inv, hchar]

/-- **Conjugation by `M` preserves Haar measure on `N`.** -/
theorem integral_nilradicalConj_of_mem_zeroLeviSubgroup (μN : Measure P.nilradicalSubgroup)
    [μN.IsHaarMeasure] (z : P.leviSubgroup) (hz : (z : G) ∈ P.zeroLeviSubgroup) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : P.nilradicalSubgroup → E) :
    ∫ n, f (P.nilradicalConj z n) ∂μN = ∫ n, f n ∂μN := by
  rw [P.integral_nilradicalConj μN z f, P.nilradicalModulus_of_mem_zeroLeviSubgroup z hz, inv_one,
    one_smul]

/-- Conjugation by `exp H`, `H ∈ 𝔞`, multiplies Haar measure on `N` by `e^{2ρ(H)}`:
`∫_N f(a n a⁻¹) dn = e^{-2ρ(H)} ∫_N f(n) dn` for `a = exp H`. -/
theorem integral_nilradicalConj_splitPartExp (μN : Measure P.nilradicalSubgroup)
    [μN.IsHaarMeasure] (H : P.splitPart) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : P.nilradicalSubgroup → E) :
    ∫ n, f (P.nilradicalConj (P.splitPartExp H) n) ∂μN =
      Real.exp (-(2 * P.rho H)) • ∫ n, f n ∂μN := by
  rw [P.integral_nilradicalConj μN _ f, P.nilradicalModulus_splitPartExp, Real.exp_neg]

end Langlands.RealReductive.ParabolicPair
