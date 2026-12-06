import Langlands.BaseChange.SatakeBlockSection
import Langlands.BaseChange.TwistedOrbitalFibreIntegration
import Mathlib.MeasureTheory.Integral.Pi

/-! # Satake evaluation of a block parabolic constant term -/

noncomputable section

open MeasureTheory MeasureTheory.Measure

namespace Langlands.BaseChange

open Correspondence GeneralLinear RankinSelberg Unramified TwistedVanDijk

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  unipotentSubgroup_secondCountable unipotentSubgroup_locallyCompact
  integralGL_compactSpace integralGL_secondCountable

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
  {k t : ℕ} {m : Fin k → ℕ} (h : ∑ i, (m i + 1) = t + 1)

local notation "B" => succBlockShape m h
local notation "T" => PadicField.canonicalTopologicalData F
local notation "G" => GeneralLinear (t + 1) F.Carrier
local notation "M" => BlockShape.Levi (succBlockShape m h) F.Carrier
local notation "U" => BlockShape.unipotentSubgroup (succBlockShape m h) F.Carrier
local notation "K" => integralGL F.Carrier (t + 1)

theorem sphericalOpenSubgroup_eq_integralGL (r : ℕ) :
    (sphericalOpenSubgroup F r).toSubgroup = integralGL F.Carrier (r + 1) := by
  ext g
  exact (Conductor.mem_integralSubgroup _ r g).trans
    (GeneralLinearGroup.mem_integralSubgroup _ _ g).symm

theorem orbitalDescentLeviHaar_eq_pi_sphericalHaar :
    orbitalDescentLeviHaar F.Carrier B = Measure.pi (fun i : Fin k => sphericalHaar F (m i)) := by
  let μ : ∀ i : Fin k, Measure (GeneralLinear (m i + 1) F.Carrier) :=
    fun i => sphericalHaar F (m i)
  let : ∀ i, (μ i).IsHaarMeasure := fun _ => inferInstance
  let : ∀ i, SigmaFinite (μ i) := fun _ => inferInstance
  let : (Measure.pi μ).IsHaarMeasure := inferInstance
  have hSet : {L : M | ∀ i, L i ∈ integralGL F.Carrier ((B).size i)} =
      Set.univ.pi (fun i : Fin k => (sphericalOpenSubgroup F (m i) :
        Set (GeneralLinear (m i + 1) F.Carrier))) := by
    ext L
    simp only [Set.mem_univ_pi, Set.mem_ofPred_eq, ← sphericalOpenSubgroup_eq_integralGL]
    rfl
  have hMass : (Measure.pi μ) {L : M | ∀ i, L i ∈ integralGL F.Carrier ((B).size i)} = 1 := by
    rw [hSet, Measure.pi_pi]
    simp [μ]
  have hSet' : {L : M | ∀ i, L i ∈ integralGL F.Carrier ((B).size i)} =
      (leviIntegralCompacts F.Carrier B : Set M) :=
    (coe_leviIntegralCompacts F.Carrier B).symm
  rw [hSet'] at hMass
  exact (haarMeasure_eq_iff (leviIntegralCompacts F.Carrier B) (Measure.pi μ)).mpr hMass

set_option maxHeartbeats 1300000 in
private theorem integral_of_right_sphericalInvariant (f : G → ℂ)
    (hf : Integrable f (sphericalHaar F t))
    (hInv : ∀ g (q : sphericalOpenSubgroup F t), f (g * q.val) = f g) :
    let μM := orbitalDescentLeviHaar F.Carrier B
    let μU := orbitalDescentRadicalHaar (E := F.Carrier) B
    Integrable (fun x : M × U => f (parabolicProduct B x).val) (μM.prod μU) ∧
      ∫ g, f g ∂(sphericalHaar F t) =
        ∫ L : M, ∫ u : U, f (parabolicProduct B (L, u)).val ∂μU ∂μM := by
  let μM := orbitalDescentLeviHaar F.Carrier B
  let μU := orbitalDescentRadicalHaar (E := F.Carrier) B
  let μK := standardCompactHaar F.Carrier (t + 1)
  let : μM.IsHaarMeasure := orbitalDescentLeviHaar_isHaarMeasure F.Carrier B
  let : μU.IsHaarMeasure := orbitalDescentRadicalHaar_isHaarMeasure B
  let : μK.IsHaarMeasure := isHaarMeasure_standardCompactHaar F.Carrier (t + 1)
  let : IsProbabilityMeasure μK := isProbabilityMeasure_standardCompactHaar F.Carrier (t + 1)
  let : SigmaFinite μM := inferInstance
  let : SigmaFinite μU := inferInstance
  let μ := μM.prod μU
  let : SigmaFinite μ := inferInstanceAs (SigmaFinite (μM.prod μU))
  have hK : sphericalHaar F t (K : Set G) = 1 := by
    rw [← sphericalOpenSubgroup_eq_integralGL]
    exact sphericalHaar_self F t
  let s (x : (M × U) × K) : G := (parabolicProduct B x.1).val * x.2.val
  have hs : Measurable s :=
    ((continuous_subtype_val.comp ((continuous_parabolicProduct B).comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)).measurable
  have hMap : sphericalHaar F t = (μ.prod μK).map s :=
    iwasawa_measure_eq B (sphericalHaar F t) μM μU μK hK
      (orbitalDescentLeviHaar_integral F.Carrier B) (orbitalDescentRadicalHaar_integral B)
  have hInv' (x : (M × U) × K) : f (s x) = f (parabolicProduct B x.1).val := by
    have hq : x.2.val ∈ (sphericalOpenSubgroup F t).toSubgroup := by
      rw [sphericalOpenSubgroup_eq_integralGL]
      exact x.2.property
    exact hInv _ ⟨x.2.val, hq⟩
  have hfMap : Integrable f ((μ.prod μK).map s) := hMap ▸ hf
  have hComp : Integrable (fun x : (M × U) × K => f (s x)) (μ.prod μK) := hfMap.comp_measurable hs
  have hInt : Integrable (fun x : M × U => f (parabolicProduct B x).val) μ := by
    obtain ⟨q, hq⟩ := hComp.prod_left_ae.exists
    exact hq.congr (ae_of_all _ fun x => hInv' (x, q))
  refine ⟨hInt, ?_⟩
  rw [hMap, integral_map hs.aemeasurable hfMap.aestronglyMeasurable]
  rw [integral_prod (fun x : (M × U) × K => f (s x)) hComp]
  simp_rw [hInv', integral_const, probReal_univ, one_smul]
  exact integral_prod _ hInt

/-- The value of an ambient Satake character on a spherical test equals the value of the
product character on a finite spherical tensor expansion of the normalized constant term. -/
def SatakeBlockConstantTermStatement (f : SphericalHeckeAlgebra F t) : Prop :=
  ∀ (z : Fin (t + 1) → ℂˣ) (ω : SphericalHeckeAlgebra F t →ₐ[ℂ] ℂ)
    (ωM : ∀ i : Fin k, SphericalHeckeAlgebra F (m i) →ₐ[ℂ] ℂ),
    IsSatakeCharacter F t (Eigenvalues.ofTuple z) ω →
    (∀ i, IsSatakeCharacter F (m i) (Eigenvalues.ofTuple (fun a => z ((B).index i a))) (ωM i)) →
    ∀ (J : Type v) [Fintype J] (α : J → ∀ i : Fin k, SphericalHeckeAlgebra F (m i)),
    (∀ L : M, ((T).leviHalfModulus B L : ℂ) *
      (∫ u : U, f (parabolicProduct B (L, u)).val
        ∂(orbitalDescentRadicalHaar (E := F.Carrier) B)) = ∑ j, ∏ i, α j i (L i)) →
    ω f = ∑ j, ∏ i, ωM i (α j i)

set_option maxHeartbeats 1400000 in
theorem satakeBlockConstantTerm (f : SphericalHeckeAlgebra F t) :
    SatakeBlockConstantTermStatement.{u, v} F h f := by
  intro z ω ωM hω hωM J _ α hCT
  let μ : ∀ i : Fin k, Measure (GeneralLinear (m i + 1) F.Carrier) :=
    fun i => sphericalHaar F (m i)
  let : ∀ i, SigmaFinite (μ i) := fun _ => inferInstance
  let μU := orbitalDescentRadicalHaar (E := F.Carrier) B
  let S := sphericalPrincipalSeriesSection F z
  let Sₘ (i : Fin k) := sphericalPrincipalSeriesSection F (fun a => z ((B).index i a))
  let g (L : M) (u : U) := f (parabolicProduct B (L, u)).val * S (parabolicProduct B (L, u)).val
  have hInt := (integral_of_right_sphericalInvariant F h (fun x => f x * S x)
    (integrable_mul_sphericalPrincipalSeriesSection F z f) (fun x q => by
      exact congrArg₂ (· * ·) (Hecke.HeckeAlgebra.Corner.rightInvariant _ _ _ f q x)
        (sphericalPrincipalSeriesSection_rightInvariant F z x q))).2
  have hInner (L : M) :
      ∫ u, g L u ∂μU = ∑ j, ∏ i, α j i (L i) * Sₘ i (L i) := by
    have hSection (u : U) : S (parabolicProduct B (L, u)).val =
        ((T).leviHalfModulus B L : ℂ) * ∏ i : Fin k, Sₘ i (L i) :=
      satakeBlockSection F h z L u
    simp only [g, hSection]
    rw [integral_mul_const, ← mul_assoc, mul_comm (∫ u : U, f (parabolicProduct B (L, u)).val ∂μU)]
    rw [hCT L, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.prod_mul_distrib]
  have hFactor (j : J) : Integrable (fun L : M => ∏ i, α j i (L i) * Sₘ i (L i)) (Measure.pi μ) :=
    Integrable.fintype_prod_dep (E := fun i : Fin k => GeneralLinear (m i + 1) F.Carrier)
      (f := fun i x => α j i x * Sₘ i x) (μ := μ)
      (fun i => integrable_mul_sphericalPrincipalSeriesSection F _ (α j i))
  calc
    ω f = ∫ x, f x * S x ∂(sphericalHaar F t) :=
      satakeCharacter_eq_integral_sphericalPrincipalSeriesSection F z ω hω f
    _ = ∫ L : M, ∫ u : U, g L u ∂μU ∂(Measure.pi μ) := by
      rw [orbitalDescentLeviHaar_eq_pi_sphericalHaar] at hInt
      exact hInt
    _ = ∫ L : M, ∑ j, ∏ i, α j i (L i) * Sₘ i (L i) ∂(Measure.pi μ) :=
      integral_congr_ae (ae_of_all _ hInner)
    _ = ∑ j, ∫ L : M, ∏ i, α j i (L i) * Sₘ i (L i) ∂(Measure.pi μ) :=
      integral_finsetSum _ (fun j _ => hFactor j)
    _ = ∑ j, ∏ i, ωM i (α j i) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_fintype_prod_eq_prod (fun i x => α j i x * Sₘ i x)]
      exact Finset.prod_congr rfl fun i _ =>
        (satakeCharacter_eq_integral_sphericalPrincipalSeriesSection F _ (ωM i) (hωM i) (α j i)).symm

end Langlands.BaseChange
