import Langlands.BaseChange.SphericalBlockConstantTermExpansion
import Langlands.BaseChange.NormalizedParabolicConstantTerm

/-! # The normalized constant term of a spherical test -/

noncomputable section

open MeasureTheory MeasureTheory.Measure

namespace Langlands.BaseChange

open Correspondence GeneralLinear RankinSelberg Unramified TwistedVanDijk HarmonicAnalysis

universe u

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

/-- The normalized constant term of a spherical test needs no average over the maximal
compact subgroup: it is the half modulus times the integral over the upper radical. -/
def SphericalNormalizedConstantTermStatement (f : SphericalHeckeAlgebra F t) : Prop :=
  ∀ L : M, normalizedParabolicConstantTerm F.Carrier B
      (Hecke.HeckeAlgebra.Corner.toBiInvariant (sphericalHaar F t) (sphericalOpenSubgroup F t)
        (sphericalOpenSubgroup_isCompact F t) f).val L =
    ((T).leviHalfModulus B L : ℂ) *
      ∫ u : U, f (parabolicProduct B (L, u)).val ∂(orbitalDescentRadicalHaar (E := F.Carrier) B)

set_option maxHeartbeats 1600000 in
theorem sphericalNormalizedConstantTerm (f : SphericalHeckeAlgebra F t) :
    SphericalNormalizedConstantTermStatement F h f := by
  intro L
  let f₀ := (Hecke.HeckeAlgebra.Corner.toBiInvariant (sphericalHaar F t)
    (sphericalOpenSubgroup F t) (sphericalOpenSubgroup_isCompact F t) f).val
  have hK (q : standardMaximalCompact F.Carrier (t + 1)) :
      (q : G) ∈ sphericalOpenSubgroup F t := by
    have hq : (q : G) ∈ (sphericalOpenSubgroup F t).toSubgroup := by
      rw [sphericalOpenSubgroup_eq_integralGL]
      exact q.property
    exact hq
  have hConj (q : standardMaximalCompact F.Carrier (t + 1)) (x : G) :
      f₀ ((q : G)⁻¹ * x * q) = f₀ x := by
    have h₁ : f₀ ((q : G)⁻¹ * x * q) = f₀ ((q : G)⁻¹ * x) :=
      Hecke.HeckeAlgebra.Corner.rightInvariant _ _ _ f ⟨_, hK q⟩ _
    have h₂ : f₀ ((q : G)⁻¹ * x) = f₀ x :=
      Hecke.HeckeAlgebra.Corner.leftInvariant _ _ _ f ⟨_, inv_mem (hK q)⟩ _
    exact h₁.trans h₂
  rw [normalizedParabolicConstantTerm_apply]
  have hInner (u : (B).unipotentRadical F.Carrier) :
      ∫ q, f₀ ((q : G)⁻¹ * (B).leviEmbedding F.Carrier L *
          (((u : (B).parabolic F.Carrier) : G)) * q)
        ∂(standardCompactHaar F.Carrier (t + 1)) =
        f₀ ((B).leviEmbedding F.Carrier L * ((u : (B).parabolic F.Carrier) : G)) := by
    have hc (q : standardMaximalCompact F.Carrier (t + 1)) :
        f₀ ((q : G)⁻¹ * (B).leviEmbedding F.Carrier L *
          (((u : (B).parabolic F.Carrier) : G)) * q) =
        f₀ ((B).leviEmbedding F.Carrier L * ((u : (B).parabolic F.Carrier) : G)) := by
      rw [mul_assoc ((q : G)⁻¹)]
      exact hConj q _
    refine (integral_congr_ae (ae_of_all _ hc)).trans ?_
    rw [integral_const, probReal_univ, one_smul]
  congr 1
  refine (integral_congr_ae (ae_of_all _ hInner)).trans ?_
  let e := (B).unipotentAmbientEquivContinuous F.Carrier
  have hCont : Continuous (fun u : U => f (parabolicProduct B (L, u)).val) :=
    f₀.continuous.comp (continuous_subtype_val.comp
      ((continuous_parabolicProduct B).comp (continuous_const.prodMk continuous_id)))
  have hmap := integral_map (μ := standardRadicalHaar F.Carrier B)
    e.continuous.measurable.aemeasurable hCont.aestronglyMeasurable
  exact hmap.symm

/-- The normalized constant term of a spherical test along a standard block parabolic is a
finite sum of products of spherical tests on the Levi blocks. The same block tests compute
every ambient Satake value of the test through the block Satake values. -/
theorem exists_normalizedConstantTerm_satakeExpansion (f : SphericalHeckeAlgebra F t) :
    ∃ (N : ℕ) (α : Fin N → ∀ i : Fin k, SphericalHeckeAlgebra F (m i)),
      (∀ L : M, normalizedParabolicConstantTerm F.Carrier B
          (Hecke.HeckeAlgebra.Corner.toBiInvariant (sphericalHaar F t)
            (sphericalOpenSubgroup F t) (sphericalOpenSubgroup_isCompact F t) f).val L =
        ∑ j, ∏ i, α j i (L i)) ∧
      ∀ (z : Fin (t + 1) → ℂˣ) (ω : SphericalHeckeAlgebra F t →ₐ[ℂ] ℂ)
        (ωM : ∀ i : Fin k, SphericalHeckeAlgebra F (m i) →ₐ[ℂ] ℂ),
        IsSatakeCharacter F t (Eigenvalues.ofTuple z) ω →
        (∀ i, IsSatakeCharacter F (m i)
          (Eigenvalues.ofTuple (fun a => z ((B).index i a))) (ωM i)) →
        ω f = ∑ j, ∏ i, ωM i (α j i) := by
  obtain ⟨N, α, hα⟩ := sphericalBlockConstantTermExpansion F h f
  exact ⟨N, α, fun L => (sphericalNormalizedConstantTerm F h f L).trans (hα L),
    fun z ω ωM hω hωM => satakeBlockConstantTerm.{u, 0} F h f z ω ωM hω hωM (Fin N) α hα⟩

end Langlands.BaseChange
