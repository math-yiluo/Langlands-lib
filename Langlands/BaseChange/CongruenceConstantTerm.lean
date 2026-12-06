import Langlands.BaseChange.SphericalNormalizedConstantTerm
import Langlands.Representation.RankinSelberg.HighlyRamified.InducedLevel
import Langlands.Representation.Whittaker.SupercuspidalCoinvariantFinitenessProof

/-! # The normalized constant term of a principal congruence indicator -/

noncomputable section

open MeasureTheory MeasureTheory.Measure

namespace Langlands.BaseChange

open Correspondence GeneralLinear RankinSelberg Unramified TwistedVanDijk HarmonicAnalysis

universe u

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

/-- The characteristic function of the principal congruence subgroup of level `a`: the elements
`g` of `GL_{n+1}(𝒪)` with `g - 1 ∈ ϖ^a M_{n+1}(𝒪)`. At `a = 0` it is all of `GL_{n+1}(𝒪)`. -/
def congruenceTest (n a : ℕ) : SchwartzBruhat (GeneralLinear (n + 1) F.Carrier) :=
  Hecke.TestFunction.characteristic
    (Conductor.principalLevelOpenSubgroup F.Carrier n a).isClopen
    (Conductor.isCompact_principalLevelOpenSubgroup F.Carrier n a)

open Classical in
theorem congruenceTest_apply (n a : ℕ) (g : GeneralLinear (n + 1) F.Carrier) :
    congruenceTest F n a g =
      if g ∈ Conductor.principalLevelSubgroup F.Carrier n a then 1 else 0 := by
  classical
  simp only [congruenceTest, Hecke.TestFunction.characteristic_apply, Set.indicator]
  rfl

variable {k t : ℕ} {m : Fin k → ℕ} (h : ∑ i, (m i + 1) = t + 1)

local notation "B" => succBlockShape m h
local notation "G" => GeneralLinear (t + 1) F.Carrier
local notation "M" => BlockShape.Levi (succBlockShape m h) F.Carrier

/-- A block diagonal element lies in the principal congruence subgroup exactly when its
blocks do. -/
theorem leviEmbedding_mem_principalLevelSubgroup_iff (a : ℕ) (L : M) :
    (B).leviEmbedding F.Carrier L ∈ Conductor.principalLevelSubgroup F.Carrier t a ↔
      ∀ i, L i ∈ Conductor.principalLevelSubgroup F.Carrier (m i) a := by
  constructor
  · intro hL i
    have := HighlyRamified.leviProjection_mem_principalLevelSubgroup F
      ((B).leviInParabolic F.Carrier L) hL i
    rwa [BlockShape.leviProjection_section] at this
  · intro hL
    have hentries : ∀ x : M, (∀ i, x i ∈ Conductor.principalLevelSubgroup F.Carrier (m i) a) →
        ∀ c d, (B).leviEmbedding F.Carrier x c d -
          (1 : Matrix (Fin (t + 1)) (Fin (t + 1)) F.Carrier) c d ∈
            UnequalRankMirabolicUnitTest.levelSet F.Carrier a := by
      intro x hx c d
      obtain ⟨⟨i, c'⟩, rfl⟩ := (B).indexEquiv.surjective c
      obtain ⟨⟨j, d'⟩, rfl⟩ := (B).indexEquiv.surjective d
      by_cases hij : i = j
      · subst hij
        have hi := ((UnequalRankMirabolicUnitTest.mem_principalLevelSubgroup_iff (x i)).mp
          (hx i)).1 c' d'
        have hone : (1 : Matrix (Fin (t + 1)) (Fin (t + 1)) F.Carrier)
            ((B).index i c') ((B).index i d') =
            (1 : Matrix (Fin (m i + 1)) (Fin (m i + 1)) F.Carrier) c' d' := by
          simp only [Matrix.one_apply, ((B).index i).injective.eq_iff]
        change (B).leviEmbedding F.Carrier x ((B).index i c') ((B).index i d') -
          (1 : Matrix (Fin (t + 1)) (Fin (t + 1)) F.Carrier)
            ((B).index i c') ((B).index i d') ∈ _
        rw [BlockShape.leviEmbedding_apply_same, hone]
        exact hi
      · have hne : (B).index i c' ≠ (B).index j d' := by
          intro he
          exact hij (Sigma.mk.inj_iff.mp ((B).indexEquiv.injective he)).1
        change (B).leviEmbedding F.Carrier x ((B).index i c') ((B).index j d') -
          (1 : Matrix (Fin (t + 1)) (Fin (t + 1)) F.Carrier)
            ((B).index i c') ((B).index j d') ∈ _
        rw [BlockShape.leviEmbedding_apply_ne _ _ _ _ _ hij, Matrix.one_apply_ne hne, sub_zero]
        exact UnequalRankMirabolicUnitTest.zero_mem_levelSet a
    refine (UnequalRankMirabolicUnitTest.mem_principalLevelSubgroup_iff _).mpr
      ⟨hentries L hL, ?_⟩
    rw [← map_inv]
    exact hentries L⁻¹ fun i => inv_mem (hL i)

/-- The normalized constant term of the principal congruence indicator of level `a` along a
standard block parabolic is the product of the block congruence indicators of level `a`,
times the radical Haar mass of the radical congruence points. -/
def CongruenceConstantTermStatement (a : ℕ) : Prop :=
  ∀ L : M, normalizedParabolicConstantTerm F.Carrier B (congruenceTest F t a) L =
    ((standardRadicalHaar F.Carrier B {u | ((u : (B).parabolic F.Carrier) : G) ∈
        Conductor.principalLevelSubgroup F.Carrier t a}).toReal : ℂ) *
      ∏ i, congruenceTest F (m i) a (L i)

set_option maxHeartbeats 1600000 in
theorem congruenceConstantTerm (a : ℕ) : CongruenceConstantTermStatement F h a := by
  classical
  intro L
  let Ka := Conductor.principalLevelSubgroup F.Carrier t a
  let χ := congruenceTest F t a
  have hK (q : standardMaximalCompact F.Carrier (t + 1)) :
      (q : G) ∈ Conductor.integralSubgroup (ValuativeRel.valuation F.Carrier).integer t :=
    (Conductor.mem_integralSubgroup _ t _).mpr
      ((GeneralLinearGroup.mem_integralSubgroup _ _ _).mp q.property)
  have hConj (q : standardMaximalCompact F.Carrier (t + 1)) (x : G) :
      χ ((q : G)⁻¹ * x * q) = χ x := by
    have hiff : (q : G)⁻¹ * x * q ∈ Ka ↔ x ∈ Ka := by
      constructor
      · intro hx
        have hc := Whittaker.SupercuspidalCoinvariantFinitenessProof.conj_mem_principalLevelSubgroup
          F.canonicalTopologicalData t a (inv_mem (hK q)) hx
        simpa [mul_assoc] using hc
      · intro hx
        exact Whittaker.SupercuspidalCoinvariantFinitenessProof.conj_mem_principalLevelSubgroup
          F.canonicalTopologicalData t a (hK q) hx
    simp only [χ, congruenceTest_apply]
    exact if_congr hiff rfl rfl
  have hprod : (∏ i, congruenceTest F (m i) a (L i)) =
      if ∀ i, L i ∈ Conductor.principalLevelSubgroup F.Carrier (m i) a then 1 else 0 := by
    simp only [congruenceTest_apply]
    rw [Finset.prod_boole]
    simp only [Finset.mem_univ, true_implies]
  have hFactor (u : (B).unipotentRadical F.Carrier) :
      χ ((B).leviEmbedding F.Carrier L * ((u : (B).parabolic F.Carrier) : G)) =
        (∏ i, congruenceTest F (m i) a (L i)) *
          (if ((u : (B).parabolic F.Carrier) : G) ∈ Ka then 1 else 0) := by
    have hiff : (B).leviEmbedding F.Carrier L * ((u : (B).parabolic F.Carrier) : G) ∈ Ka ↔
        (∀ i, L i ∈ Conductor.principalLevelSubgroup F.Carrier (m i) a) ∧
          ((u : (B).parabolic F.Carrier) : G) ∈ Ka := by
      constructor
      · intro hx
        have hL : ∀ i, L i ∈ Conductor.principalLevelSubgroup F.Carrier (m i) a := by
          intro i
          have := HighlyRamified.leviProjection_mem_principalLevelSubgroup F
            ((B).leviInParabolic F.Carrier L * (u : (B).parabolic F.Carrier)) hx i
          rwa [map_mul, BlockShape.leviProjection_section, u.property, mul_one] at this
        refine ⟨hL, ?_⟩
        have hE := (leviEmbedding_mem_principalLevelSubgroup_iff F h a L).mpr hL
        simpa using Ka.mul_mem (Ka.inv_mem hE) hx
      · rintro ⟨hL, hu⟩
        exact Ka.mul_mem ((leviEmbedding_mem_principalLevelSubgroup_iff F h a L).mpr hL) hu
    rw [hprod]
    simp only [χ, congruenceTest_apply]
    rw [if_congr hiff rfl rfl]
    split_ifs <;> simp_all
  rw [normalizedParabolicConstantTerm_apply]
  have hInner (u : (B).unipotentRadical F.Carrier) :
      ∫ q, χ ((q : G)⁻¹ * (B).leviEmbedding F.Carrier L *
          (((u : (B).parabolic F.Carrier) : G)) * q)
        ∂(standardCompactHaar F.Carrier (t + 1)) =
        (∏ i, congruenceTest F (m i) a (L i)) *
          (if ((u : (B).parabolic F.Carrier) : G) ∈ Ka then 1 else 0) := by
    have hc (q : standardMaximalCompact F.Carrier (t + 1)) :
        χ ((q : G)⁻¹ * (B).leviEmbedding F.Carrier L *
          (((u : (B).parabolic F.Carrier) : G)) * q) =
        χ ((B).leviEmbedding F.Carrier L * ((u : (B).parabolic F.Carrier) : G)) := by
      rw [mul_assoc ((q : G)⁻¹)]
      exact hConj q _
    refine (integral_congr_ae (ae_of_all _ hc)).trans ?_
    rw [integral_const, probReal_univ, one_smul]
    exact hFactor u
  refine (congrArg _ (integral_congr_ae (ae_of_all _ hInner))).trans ?_
  have hS : MeasurableSet {u : (B).unipotentRadical F.Carrier |
      ((u : (B).parabolic F.Carrier) : G) ∈ Ka} :=
    ((Conductor.principalLevelOpenSubgroup F.Carrier t a).isOpen.preimage
      (continuous_subtype_val.comp continuous_subtype_val)).measurableSet
  have hInt : ∫ u : (B).unipotentRadical F.Carrier,
      (if ((u : (B).parabolic F.Carrier) : G) ∈ Ka then (1 : ℂ) else 0)
        ∂(standardRadicalHaar F.Carrier B) =
      ((standardRadicalHaar F.Carrier B {u | ((u : (B).parabolic F.Carrier) : G) ∈ Ka}).toReal :
        ℂ) := by
    have he : (fun u : (B).unipotentRadical F.Carrier =>
        if ((u : (B).parabolic F.Carrier) : G) ∈ Ka then (1 : ℂ) else 0) =
        {u : (B).unipotentRadical F.Carrier | ((u : (B).parabolic F.Carrier) : G) ∈ Ka}.indicator
          (fun _ => (1 : ℂ)) := by
      funext u
      simp [Set.indicator]
    rw [he, integral_indicator_const _ hS, Measure.real, Complex.real_smul, mul_one]
  rw [integral_const_mul, hInt]
  by_cases hL : ∀ i, L i ∈ Conductor.principalLevelSubgroup F.Carrier (m i) a
  · have hδ : (LocalFieldData.ofInstances F.Carrier).leviHalfModulus B L = 1 := by
      let T := F.canonicalTopologicalData
      have hsph : ∀ i, L i ∈ sphericalOpenSubgroup F (m i) := by
        intro i
        have h0 := Conductor.principalLevelSubgroup_antitone F.Carrier (m i) (Nat.zero_le a) (hL i)
        rw [Conductor.principalLevelSubgroup_zero] at h0
        exact h0
      have hNorm : L ∈ T.normOneLevi B :=
        (T.mem_normOneLevi _ _).mpr fun i => determinantNorm_eq_one_of_mem_spherical F (hsph i)
      exact (T.leviHalfModulus_eq_one _ _).mpr (T.normOneLevi_le_ker_leviModulus _ hNorm)
    rw [hδ, Units.val_one, one_mul, mul_comm]
  · rw [hprod]
    simp [hL]

end Langlands.BaseChange
