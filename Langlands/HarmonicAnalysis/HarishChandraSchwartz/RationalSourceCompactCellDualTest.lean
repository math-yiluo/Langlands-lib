import Langlands.Representation.Plancherel.RationalSourceGammaGlobal
import Langlands.Representation.Plancherel.DynamicOppositeNonvanishing

/-! # Smooth-dual test vectors on the opposite compact cell -/

noncomputable section

universe u uV

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Topology
open scoped CategoryTheory.MonObj ENNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.BruhatTits.DynamicUnipotentContainment
open Langlands.Haar Langlands.Aubert.General Langlands.Induction

namespace Langlands.Plancherel.RationalDynamicSource

open DynamicOppositeNonvanishing StandardIntertwining

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]

attribute [local instance] sourceGlobalPointTopology sourceGlobalPointMeasurable
  sourceGlobalPointBorel sourceGlobalFieldT2 sourceGlobalPointTopologicalGroup
  sourceGlobalPointT2 sourceGlobalPointLocallyCompact sourceGlobalPointNonarchimedean
  sourceGlobalFieldSecondCountable sourceGlobalPointSecondCountable subgroupSecondCountableGlobal
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsAffine

variable (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (K : OpenSubgroup (RationalPoint F G.X)) (hK : IsCompact (K : Set (RationalPoint F G.X)))
  (A : SmoothRep.{0, u, uV} ℂ (DynamicOppositeStandardIntertwining.levi χ))

set_option hygiene false in
local notation "Γ" => RationalPoint F G.X
set_option hygiene false in
local notation "P" => SubgroupFunctor.carrier (Dynamic.parabolic χ) (Over.mk (𝟙 (Spec (CommRingCat.of F))))
set_option hygiene false in
local notation "Uo" => unipotentPoints (oppositeCocharacter χ)
set_option hygiene false in
local notation "d" => DynamicOppositeStandardIntertwining.decomposition χ
set_option hygiene false in
local notation "hU" => isClosed_unipotentPoints χ
set_option hygiene false in
local notation "I" => normalizedInductionFunctor d hU
set_option hygiene false in
local notation "evDual" => eval P (inducingRepresentation d hU A.contragredient)

/-- The opposite-cell test vector in the normalized induction of the smooth dual. -/
def compactCellDualTest (hG : IsConnectedReductive G) (Q : OpenSubgroup Γ)
    (hQ : IsCompact (Q : Set Γ)) (ℓ₀ : SmoothDual A.representation)
    (hℓ : ℓ₀ ∈ fixedVectors (leviInflatedInducingRepresentation d hU A.contragredient)
      (conjOpenSubgroup P Q 1).toSubgroup) : (I).obj A.contragredient :=
  (normalizedInductionLeviEquiv d hU
    (DynamicOppositeCanonicalScalar.radical_unimodular χ hG) A.contragredient).symm
      (sourceTestVector d hU A.contragredient Q hQ ℓ₀ hℓ)

set_option maxHeartbeats 3200000 in
/-- Any smooth inducing functional is realized, up to a positive scalar, by
integrating a dual test vector supported in the opposite compact cell. Its
restriction to the opposite radical has compact support. -/
theorem exists_compactCellDualTest (hG : IsConnectedReductive G) (ℓ₀ : SmoothDual A.representation) :
    ∃ ℓ : (I).obj A.contragredient,
      (∀ g : Γ, evDual ℓ g ≠ 0 → ∃ p : P, ∃ u : Uo, (u : Γ) ∈ K ∧ g = (p : Γ) * (u : Γ)) ∧
      HasCompactSupport (fun u : Uo => evDual ℓ (u : Γ)) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ v₀ : A,
        (∫ u in {u : Uo | (u : Γ) ∈ K}, (evDual ℓ (u : Γ)).val v₀
          ∂radicalHaar (oppositeCocharacter χ) K hK) = (c : ℂ) * ℓ₀.val v₀ ∧
        (∫ u : Uo, (evDual ℓ (u : Γ)).val v₀
          ∂radicalHaar (oppositeCocharacter χ) K hK) = (c : ℂ) * ℓ₀.val v₀ := by
  have := hG.smooth
  let B := Langlands.twist (HaarModulus.closedHalfCharacter (unipotentPoints χ) hU
    (DynamicOppositeStandardIntertwining.levi χ) (d).levi_le_normalizer) A.contragredient.representation
  have hB : IsSmooth B :=
    (isSmooth_twist_iff _ _ (HaarModulus.isOpen_ker_closedHalfCharacter _ _ _ _)).mpr
      A.contragredient.isSmooth
  obtain ⟨S, hS⟩ := hB ℓ₀
  obtain ⟨W, hW, hWQ⟩ := exists_nhds_fixedVectors_comp_projection d
    (DynamicOppositeCanonicalScalar.projection_continuous χ) B S ℓ₀ hS
  obtain ⟨Q, hQc, hQ, hfac⟩ := exists_factored_compactOpen_subset χ hG
    (inter_mem hW (K.isOpen.mem_nhds K.one_mem))
  have hQK : (Q : Set Γ) ⊆ K := fun _ h => (hQ h).2
  have hℓ := hWQ Q fun _ h => (hQ h).1
  let ℓ := compactCellDualTest χ A hG Q hQc ℓ₀ hℓ
  let e (g : Γ) := eval P (leviInflatedInducingRepresentation d hU A.contragredient)
    (sourceTestVector d hU A.contragredient Q hQc ℓ₀ hℓ) g
  have he (g : Γ) : evDual ℓ g = e g :=
    normalizedInductionLeviEquiv_symm_eval d hU
      (DynamicOppositeCanonicalScalar.radical_unimodular χ hG) A.contragredient _ g
  have hPQ {g : Γ} (hg : evDual ℓ g ≠ 0) : ∃ p ∈ P, ∃ k ∈ Q, g = p * k := by
    by_contra hn
    exact hg ((he g).trans (sourceTestVector_eval_eq_zero d hU A.contragredient Q hQc ℓ₀ hℓ g hn))
  have hsupp (g : Γ) (hg : evDual ℓ g ≠ 0) :
      ∃ p : P, ∃ u : Uo, (u : Γ) ∈ K ∧ g = (p : Γ) * (u : Γ) := by
    obtain ⟨p, hp, k, hk, hg'⟩ := hPQ hg
    obtain ⟨o, ho, z, hz, w, hw, hoQ, _, hk'⟩ := hfac k⁻¹ (Q.inv_mem hk)
    have heq : k = w⁻¹ * z⁻¹ * o⁻¹ := by
      rw [← inv_inv k, hk', mul_inv_rev, mul_inv_rev, mul_assoc]
    refine ⟨⟨p * (w⁻¹ * z⁻¹), mul_mem hp
      (mul_mem (inv_mem ((d).unipotent_le hw)) (inv_mem ((d).levi_le hz)))⟩,
      ⟨o⁻¹, inv_mem ho⟩, hQK (Q.inv_mem hoQ), ?_⟩
    change g = p * (w⁻¹ * z⁻¹) * o⁻¹
    rw [hg', heq]
    simp only [mul_assoc]
  let UQ := targetCompactOpen Uo Q
  have hUQ : IsCompact (UQ : Set Uo) :=
    targetCompactOpen_isCompact Uo (isClosed_unipotentPoints (oppositeCocharacter χ)) Q hQc
  have hval (u : Uo) : evDual ℓ (u : Γ) = (UQ : Set Uo).indicator (fun _ => ℓ₀) u := by
    by_cases hu : (u : Γ) ∈ Q
    · rw [Set.indicator_of_mem (show u ∈ UQ from hu), he]
      have hn := sourceTestVector_eval_mul d hU A.contragredient Q hQc ℓ₀ hℓ 1 ⟨u, hu⟩
      rw [map_one] at hn
      change e (1 * (u : Γ)) = ℓ₀ at hn
      simpa only [one_mul] using hn
    · rw [Set.indicator_of_notMem (show u ∉ UQ from hu)]
      by_contra hne
      obtain ⟨z, hz, q, hq, hqo, heq⟩ := forward_hasSourceLocalProduct χ Q hfac
        u u.property (hPQ hne)
      have hzO : z ∈ Uo := by
        have h : (u : Γ) * q⁻¹ ∈ Uo := mul_mem u.property (inv_mem hqo)
        rwa [heq, mul_inv_cancel_right] at h
      have hz1 := Dynamic.eq_one_of_mem_opposite_unipotent_of_mem_parabolic χ hzO
        ((d).unipotent_le hz)
      exact hu (by rw [heq, hz1, one_mul]; exact hq)
  have hcs : HasCompactSupport (fun u : Uo => evDual ℓ (u : Γ)) := by
    refine HasCompactSupport.intro hUQ ?_
    intro u hu
    rw [hval, Set.indicator_of_notMem hu]
    rfl
  let measure := radicalHaar (oppositeCocharacter χ) K hK
  have hμ : 0 < (measure UQ).toReal := ENNReal.toReal_pos
    (UQ.isOpen.measure_ne_zero _ ⟨1, UQ.one_mem⟩) hUQ.measure_lt_top.ne
  refine ⟨ℓ, hsupp, hcs, (measure UQ).toReal, hμ, fun v₀ => ?_⟩
  have hfun (u : Uo) : (evDual ℓ (u : Γ)).val v₀ =
      (UQ : Set Uo).indicator (fun _ => ℓ₀.val v₀) u := by
    rw [hval]
    by_cases hu : u ∈ UQ <;> simp [hu]
  constructor
  · change (∫ u in {u : Uo | (u : Γ) ∈ K}, (evDual ℓ (u : Γ)).val v₀ ∂measure) = _
    simp only [hfun]
    have hsub : (UQ : Set Uo) ⊆ {u : Uo | (u : Γ) ∈ K} := fun _ h => hQK h
    rw [setIntegral_indicator UQ.isOpen.measurableSet,
      Set.inter_eq_right.mpr hsub, setIntegral_const, measureReal_def, Complex.real_smul]
  · change (∫ u : Uo, (evDual ℓ (u : Γ)).val v₀ ∂measure) = _
    simp only [hfun]
    rw [integral_indicator UQ.isOpen.measurableSet, setIntegral_const, measureReal_def,
      Complex.real_smul]

end Langlands.Plancherel.RationalDynamicSource
