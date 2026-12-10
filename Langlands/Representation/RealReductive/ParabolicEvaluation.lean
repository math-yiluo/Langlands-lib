import Langlands.Algebra.LieCentralRadicalBaseChange
import Langlands.Representation.Archimedean.RealLargeLanglandsQuotientReduction
import Langlands.Representation.RealReductive.InductionExtension
import Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthStatement
import Langlands.Representation.RealReductive.InnerTypeEnvelopingCenterProof
import Langlands.Representation.RealReductive.NormalizedInductionSmoothComparisonStatement
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraStatement

/-! # Evaluation at the identity in normalized induction -/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

namespace Langlands.RealReductive

open Langlands.FiniteVectors

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

namespace ParabolicPair

/-- Insertion of a split vector into the ambient real Lie algebra. -/
def splitLieMap : P.splitPart →ₗ[ℝ] R.lieAlgebra :=
  Submodule.inclusion P.splitPart_le

/-- The Lie map of the included zero Levi subgroup. -/
def zeroLeviLieMap (hz : ZeroLeviLieAlgebraStatement.{u, v}) :
    P.zeroLevi.lieAlgebra →ₗ⁅ℝ⁆ R.lieAlgebra :=
  LieSubalgebra.inclusion fun X hX => ((hz 𝔸 G R P X).mp hX).choose

theorem exp_zeroLeviLieMap (hz : ZeroLeviLieAlgebraStatement.{u, v})
    (X : P.zeroLevi.lieAlgebra) :
    R.exp (P.zeroLeviLieMap hz X) = (P.zeroLevi.exp X : G) := by
  apply R.toUnits_injective
  rw [← P.zeroLevi_toUnits_apply, R.toUnits_exp, P.zeroLevi.toUnits_exp]
  rfl

/-- The inclusion \(K_M\to K\). -/
def zeroLeviCompactMap : P.zeroLevi.maximalCompact →* R.maximalCompact where
  toFun k := ⟨((k : P.zeroLeviSubgroup) : G), by
    change (k : P.zeroLeviSubgroup) ∈ R.maximalCompact.subgroupOf P.zeroLeviSubgroup
    exact (congrArg (fun L : Subgroup P.zeroLeviSubgroup => k.val ∈ L)
      P.zeroLevi_maximalCompact).mp k.prop⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private abbrev inducedFrechet (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
    (ν : P.ComplexDual) := (P.normalizedInduction σ ν).toFrechet

private abbrev inducedHC (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
    (ν : P.ComplexDual) := harishChandraSpace R (inducedFrechet P σ ν)

private abbrev inducingHC (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) :=
  harishChandraSpace P.zeroLevi σ.toFrechet

variable {P} {σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup} {ν : P.ComplexDual}

variable (represent : inducedHC P σ ν →ₗ[ℂ] P.normalizedInductionSmooth σ ν)

/-- Evaluation at one on the given covariant representatives. -/
def inducedEvaluationRaw : inducedHC P σ ν →ₗ[ℂ] σ.toFrechet.Space where
  toFun a := (represent a).val 1
  map_add' a b := by rw [map_add]; rfl
  map_smul' c a := by rw [map_smul]; rfl

variable (hK : ∀ (k : R.maximalCompact) (a : inducedHC P σ ν),
    represent (harishChandraKAction R (inducedFrechet P σ ν) k a) =
      P.normalizedInductionTranslation σ ν (k : G) (represent a))
  (hD : ∀ (X : R.lieAlgebra) (a : inducedHC P σ ν) (g : G),
    HasDerivAt (fun t : ℝ => (represent a).val ((R.exp (t • X))⁻¹ * g))
      ((represent (harishChandraLieOperator R (inducedFrechet P σ ν) X a)).val g) 0)

include hK in
theorem inducedEvaluationRaw_K (k : P.zeroLevi.maximalCompact) (a : inducedHC P σ ν) :
    inducedEvaluationRaw represent (harishChandraKAction R (inducedFrechet P σ ν) (P.zeroLeviCompactMap k) a) =
      σ.toFrechet.action (k : P.zeroLeviSubgroup) (inducedEvaluationRaw represent a) := by
  let m : P.zeroLeviSubgroup := k
  change (represent (harishChandraKAction R (inducedFrechet P σ ν) (P.zeroLeviCompactMap k) a)).val 1 =
    σ.action m ((represent a).val 1)
  rw [hK, normalizedInductionTranslation_apply, mul_one]
  change (represent a).val (↑(m⁻¹) : G) = _
  have h := apply_mul_of_mem_normalizedInductionSmooth (represent a).prop 1
    (m⁻¹ : P.zeroLeviSubgroup) (m⁻¹).prop
  change (represent a).val (1 * ↑(m⁻¹)) = σ.action (m⁻¹)⁻¹ ((represent a).val 1) at h
  simpa only [one_mul, inv_inv] using h

include hD in
theorem inducedEvaluationRaw_hasLieDerivative (hz : ZeroLeviLieAlgebraStatement.{u, v})
    (X : P.zeroLevi.lieAlgebra) (a : inducedHC P σ ν) :
    HasLieDerivativeFrechet P.zeroLevi σ.toFrechet X (inducedEvaluationRaw represent a)
      (inducedEvaluationRaw represent (harishChandraLieOperator R (inducedFrechet P σ ν) (P.zeroLeviLieMap hz X) a)) := by
  have h := hD (P.zeroLeviLieMap hz X) a 1
  have horbit (t : ℝ) :
      (represent a).val ((R.exp (t • P.zeroLeviLieMap hz X))⁻¹ * 1) =
        σ.action (P.zeroLevi.exp (t • X)) ((represent a).val 1) := by
    rw [mul_one, ← map_smul, P.exp_zeroLeviLieMap]
    let m := P.zeroLevi.exp (t • X)
    change (represent a).val (↑(m⁻¹) : G) = σ.action m ((represent a).val 1)
    have hcov := apply_mul_of_mem_normalizedInductionSmooth (represent a).prop 1
      (m⁻¹ : P.zeroLeviSubgroup) (m⁻¹).prop
    change (represent a).val (1 * ↑(m⁻¹)) = σ.action (m⁻¹)⁻¹ ((represent a).val 1) at hcov
    simpa only [one_mul, inv_inv] using hcov
  simp only [horbit] at h
  unfold HasLieDerivativeFrechet
  change Filter.Tendsto (fun t : ℝ => t⁻¹ • (σ.action (P.zeroLevi.exp (t • X))
    ((represent a).val 1) - (represent a).val 1)) _
    (nhds ((represent (harishChandraLieOperator R (inducedFrechet P σ ν)
      (P.zeroLeviLieMap hz X) a)).val 1))
  simpa only [zero_add, zero_smul, RealReductiveGroup.exp_zero, map_one, one_apply_eq_self] using
    h.tendsto_slope_zero

include hD in
private theorem inducedEvaluationRaw_smooth (hz : ZeroLeviLieAlgebraStatement.{u, v}) (a : inducedHC P σ ν) :
    inducedEvaluationRaw represent a ∈ smoothVectorsFrechet P.zeroLevi σ.toFrechet := by
  let D (Xs : List P.zeroLevi.lieAlgebra) : inducedHC P σ ν → inducedHC P σ ν :=
    Xs.foldr (fun X f a =>
      harishChandraLieOperator R (inducedFrechet P σ ν) (P.zeroLeviLieMap hz X) (f a)) id
  have hword (Xs : List P.zeroLevi.lieAlgebra) :
      iteratedLieDerivativeFrechet P.zeroLevi σ.toFrechet Xs (inducedEvaluationRaw represent a) =
        inducedEvaluationRaw represent (D Xs a) := by
    induction Xs with
    | nil => simp only [iteratedLieDerivativeFrechet_nil, D, List.foldr_nil, id_eq]
    | cons X Xs ih =>
      rw [iteratedLieDerivativeFrechet_cons, ih]
      simpa only [D, List.foldr_cons] using
        (inducedEvaluationRaw_hasLieDerivative represent hD hz X (D Xs a)).lieDerivativeFrechet_eq
  apply (mem_smoothVectorsFrechet_iff _ _ _).mpr
  intro Xs
  refine ⟨fun X => ?_, ?_⟩
  · rw [hword Xs, hword (X :: Xs)]
    simpa only [D, List.foldr_cons] using
      inducedEvaluationRaw_hasLieDerivative represent hD hz X (D Xs a)
  · rw [hword Xs]
    exact σ.continuous_action.comp (continuous_id.prodMk continuous_const)

include hK in
private theorem inducedEvaluationRaw_finite (a : inducedHC P σ ν) :
    IsFiniteVector (σ.toFrechet.linearRepresentation.comp P.zeroLevi.maximalCompact.subtype)
      (inducedEvaluationRaw represent a) := by
  let W := orbitSpan (harishChandraKAction R (inducedFrechet P σ ν)) a
  have : FiniteDimensional ℂ W := (isHarishChandraModuleOf_harishChandra R (inducedFrechet P σ ν)).2.2.1 a
  apply Submodule.finiteDimensional_of_le (S₂ := W.map (inducedEvaluationRaw represent))
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  change σ.toFrechet.action (k : P.zeroLeviSubgroup) (inducedEvaluationRaw represent a) ∈ _
  rw [← inducedEvaluationRaw_K represent hK k a]
  exact Submodule.mem_map_of_mem
    (action_mem_orbitSpan (harishChandraKAction R (inducedFrechet P σ ν)) (P.zeroLeviCompactMap k) a)

include hK hD in
/-- Evaluation carries smooth compact-finite vectors into the inducing
Harish-Chandra space. -/
def inducedEvaluation (hz : ZeroLeviLieAlgebraStatement.{u, v}) : inducedHC P σ ν →ₗ[ℂ] inducingHC P σ :=
  (inducedEvaluationRaw represent).codRestrict (inducingHC P σ) fun a =>
    (mem_harishChandraSpace_iff _ _ _).mpr
      ⟨inducedEvaluationRaw_finite represent hK a, inducedEvaluationRaw_smooth represent hD hz a⟩

theorem inducedEvaluation_lie_tmul (hz : ZeroLeviLieAlgebraStatement.{u, v})
    {ρσ : Representation ℂ P.zeroLevi.maximalCompact (inducingHC P σ)}
    {dσ : P.zeroLevi.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (inducingHC P σ)}
    (hσ : IsHarishChandraModuleOf P.zeroLevi σ.toFrechet ρσ dσ)
    (X : P.zeroLevi.lieAlgebra) (a : inducedHC P σ ν) :
    inducedEvaluation represent hK hD hz (harishChandraLieOperator R (inducedFrechet P σ ν) (P.zeroLeviLieMap hz X) a) =
      dσ ((1 : ℂ) ⊗ₜ[ℝ] X) (inducedEvaluation represent hK hD hz a) := by
  apply Subtype.ext
  rw [hσ.2.1]
  exact (inducedEvaluationRaw_hasLieDerivative represent hD hz X a).lieDerivativeFrechet_eq.symm

include hD in
/-- The right covariance turns the split derivative of left translation
into the scalar \(\nu+\rho_P\) at the identity. -/
theorem inducedEvaluationRaw_split (X : P.splitPart) (a : inducedHC P σ ν) :
    inducedEvaluationRaw represent (harishChandraLieOperator R (inducedFrechet P σ ν) (P.splitLieMap X) a) =
      (ν X + (P.rho X : ℂ)) • inducedEvaluationRaw represent a := by
  let c := ν X + (P.rho X : ℂ)
  have horbit (t : ℝ) :
      (represent a).val ((R.exp (t • P.splitLieMap X))⁻¹ * 1) =
        Complex.exp ((t : ℂ) * c) • inducedEvaluationRaw represent a := by
    have h := (represent a).prop.2 1 1 (-(t • X)) 1
    rw [P.coverA_id] at h
    change (represent a).val (1 * 1 * R.exp (P.splitLieMap (-(t • X))) * 1) = _ at h
    rw [one_mul, one_mul, mul_one, map_neg, map_smul, R.exp_neg] at h
    rw [mul_one, h]
    simp only [map_neg, map_smul, Complex.ofReal_neg, ← neg_add_rev,
      neg_neg, inv_one, map_one, one_apply_eq_self]
    congr 2
    rw [Complex.real_smul]
    simp [c, mul_add, add_comm]
  have hs : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * c)) c 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const c).cexp)
  have h := hD (P.splitLieMap X) a 1
  simp only [horbit] at h
  exact h.unique (hs.smul_const ((represent a).val 1))

include hD in
/-- Evaluation at the identity kills the left derivative in a nilradical
direction because inducing functions are right \(N\)-invariant. -/
theorem inducedEvaluationRaw_nil {X : R.lieAlgebra} (hX : (X : 𝔸) ∈ P.nilradical) (a : inducedHC P σ ν) :
    inducedEvaluationRaw represent (harishChandraLieOperator R (inducedFrechet P σ ν) X a) = 0 := by
  have horbit (t : ℝ) :
      (represent a).val ((R.exp (t • X))⁻¹ * 1) = (represent a).val 1 := by
    have hn : (R.exp (t • X))⁻¹ ∈ P.coverN (MonoidHom.id G) := by
      rw [P.coverN_id]
      exact P.nilradicalSubgroup.inv_mem (P.exp_mem_nilradicalSubgroup (P.nilradical.smul_mem t hX))
    have h := (represent a).prop.2 1 1 0 ⟨_, hn⟩
    simpa [P.coverA_id_zero] using h
  have h := hD X a 1
  simp only [horbit] at h
  exact h.unique (hasDerivAt_const _ _)

include hK in
/-- Evaluation on all compact translates separates induced vectors. -/
theorem eq_zero_of_inducedEvaluationRaw_K_eq_zero
    (hembed : ∀ a, P.normalizedInductionEmbed σ ν (represent a) = (a : (inducedFrechet P σ ν).Space))
    {a : inducedHC P σ ν} (ha : ∀ k : R.maximalCompact,
      inducedEvaluationRaw represent (harishChandraKAction R (inducedFrechet P σ ν) k a) = 0) : a = 0 := by
  have hk (k : R.maximalCompact) : (represent a).val k = 0 := by
    have h := ha k⁻¹
    change (represent (harishChandraKAction R (inducedFrechet P σ ν) k⁻¹ a)).val 1 =
      (0 : σ.Space) at h
    rw [hK, normalizedInductionTranslation_apply, mul_one] at h
    simpa using h
  have hf : represent a = 0 := by
    apply Subtype.ext
    funext g
    obtain ⟨k, s, rfl⟩ := P.exists_compact_mul_inducing g
    rw [P.apply_mul_inducing_of_mem_normalizedInductionSmooth σ ν (represent a).prop, hk, map_zero]
    rfl
  apply Subtype.ext
  rw [← hembed, hf, map_zero]
  rfl

private theorem harishChandraKAction_commute_center (hR : R.IsInnerType)
    (z : R.envelopingCenter) (k : R.maximalCompact) (a : inducedHC P σ ν) :
    harishChandraKAction R (inducedFrechet P σ ν) k
      (UniversalEnvelopingAlgebra.lift ℂ (harishChandraLieAction R (inducedFrechet P σ ν)) z.val a) =
    UniversalEnvelopingAlgebra.lift ℂ (harishChandraLieAction R (inducedFrechet P σ ν)) z.val
      (harishChandraKAction R (inducedFrechet P σ ν) k a) := by
  let π := inducedFrechet P σ ν
  let d := harishChandraLieAction R π
  let ρ := harishChandraKAction R π
  let A := R.complexAdjoint (k : G)
  let U (D : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (inducedHC P σ ν)) :=
    UniversalEnvelopingAlgebra.lift ℂ D
  have hA (X : R.complexLieAlgebra) : R.pairAdjoint k X = A X := rfl
  have hKLie (X : R.complexLieAlgebra) (a : inducedHC P σ ν) :
      ρ k (d X a) = (d.comp A.toLieHom) X (ρ k a) := by
    have h := (isHarishChandraModuleOf_harishChandra R π).2.2.2.2.2 k X a
    change ρ k (d X a) = d (R.pairAdjoint k X) (ρ k a) at h
    rw [hA] at h
    exact h
  have hU : U (d.comp A.toLieHom) = (U d).comp (R.envelopingAdjoint (k : G)).toAlgHom := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    change U (d.comp A.toLieHom) (UniversalEnvelopingAlgebra.ι ℂ X) =
      U d (R.envelopingAdjoint (k : G) (UniversalEnvelopingAlgebra.ι ℂ X))
    rw [R.envelopingAdjoint_ι]
    simp only [U, UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply]
    rfl
  have h := Langlands.Archimedean.envelopingAction_intertwine d (d.comp A.toLieHom)
    (ρ k) hKLie z.val a
  change ρ k (U d z.val a) = U (d.comp A.toLieHom) z.val (ρ k a) at h
  rw [hU, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    innerTypeEnvelopingCenter 𝔸 G R hR (k : G) z.val z.prop] at h
  exact h

include hK in
/-- In inner type, a central scalar identity at the identity of the group
determines the central action on the whole Harish-Chandra module. -/
theorem hasSpecifiedInfinitesimalCharacter_of_inducedEvaluationRaw
    (hR : R.IsInnerType)
    (hembed : ∀ a, P.normalizedInductionEmbed σ ν (represent a) = (a : (inducedFrechet P σ ν).Space))
    (χ : R.envelopingCenter →ₐ[ℂ] ℂ)
    (hχ : ∀ (z : R.envelopingCenter) (a : inducedHC P σ ν),
      inducedEvaluationRaw represent
        (UniversalEnvelopingAlgebra.lift ℂ (harishChandraLieAction R (inducedFrechet P σ ν)) z.val a) =
        χ z • inducedEvaluationRaw represent a) :
    HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R (inducedFrechet P σ ν)) χ := by
  intro z
  apply LinearMap.ext
  intro a
  rw [Module.algebraMap_end_apply]
  apply sub_eq_zero.mp
  apply eq_zero_of_inducedEvaluationRaw_K_eq_zero represent hK hembed
  intro k
  rw [map_sub, map_smul, map_sub, map_smul,
    harishChandraKAction_commute_center hR, hχ, sub_self]

end ParabolicPair

end Langlands.RealReductive
