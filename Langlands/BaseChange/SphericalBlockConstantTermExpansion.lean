import Langlands.BaseChange.SatakeBlockConstantTerm
import Langlands.HarmonicAnalysis.Distribution.Subspace
import Langlands.Representation.Hecke.BiInvariantPiProduct
import Langlands.Group.HaarModulus

/-! # Finite spherical expansions of block parabolic constant terms -/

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
local notation "K" => integralGL F.Carrier (t + 1)

/-- Levi points normalize the upper radical. -/
private theorem leviEmbedding_mem_normalizer (a : M) :
    (B).leviEmbedding F.Carrier a ∈ Subgroup.normalizer ((U : Subgroup G) : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro y
  constructor
  · intro hy
    simpa [map_inv] using leviEmbedding_conj_mem_unipotentSubgroup (B) a⁻¹ hy
  · intro hy
    simpa [mul_assoc] using leviEmbedding_conj_mem_unipotentSubgroup (B) a hy

/-- Conjugation of the upper radical by a Levi point. -/
private abbrev radicalConj (a : M) : U ≃ₜ* U :=
  HaarModulus.normalizerConj U ⟨_, leviEmbedding_mem_normalizer F h a⟩

/-- Conjugation by an integral Levi point preserves the normalized radical Haar measure. -/
private theorem map_radicalConj (a : M) (ha : ∀ i, a i ∈ integralGL F.Carrier ((B).size i)) :
    (orbitalDescentRadicalHaar (E := F.Carrier) B).map (radicalConj F h a) =
      orbitalDescentRadicalHaar (E := F.Carrier) B := by
  let μU := orbitalDescentRadicalHaar (E := F.Carrier) B
  let φ := radicalConj F h a
  let g := (B).leviEmbedding F.Carrier a
  have hg : g ∈ K := (leviEmbedding_mem_integralGL_iff B a).mpr ha
  have hpre : φ ⁻¹' {y : U | (y : G) ∈ K} = {y : U | (y : G) ∈ K} := by
    ext y
    change g * y.val * g⁻¹ ∈ K ↔ y.val ∈ K
    constructor
    · intro hy
      have hy' := (K).mul_mem ((K).mul_mem ((K).inv_mem hg) hy) hg
      simpa [mul_assoc] using hy'
    · intro hy
      exact (K).mul_mem ((K).mul_mem hg hy) ((K).inv_mem hg)
  have hS := mulEquivHaarChar_smul_preimage μU (X := {y : U | (y : G) ∈ K}) φ
  rw [hpre, orbitalDescentRadicalHaar_integral] at hS
  have hc : mulEquivHaarChar φ = 1 := by
    simp only [ENNReal.smul_def, smul_eq_mul, mul_one] at hS
    exact_mod_cast hS
  have hmap := mulEquivHaarChar_smul_map μU φ
  rwa [hc, one_smul] at hmap

private theorem isLocallyConstant_blockLeviHalfModulus :
    IsLocallyConstant (fun L : M => ((T).leviHalfModulus B L : ℂ)) := by
  let δ := (T).leviHalfModulus B
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro L
  refine ⟨(fun x => L⁻¹ * x) ⁻¹' (δ.ker : Set M),
    ((T).isOpen_ker_leviHalfModulus B).preimage
      (continuous_const.mul continuous_id), by simp, ?_⟩
  intro x hx
  have he : δ (L⁻¹ * x) = 1 := hx
  rw [map_mul, map_inv, inv_mul_eq_one] at he
  exact congrArg Units.val he.symm

private theorem leviHalfModulus_eq_one_of_spherical (a : M)
    (ha : ∀ i, a i ∈ sphericalOpenSubgroup F (m i)) :
    (T).leviHalfModulus B a = 1 := by
  have hNorm : a ∈ (T).normOneLevi B :=
    ((T).mem_normOneLevi _ _).mpr fun i => determinantNorm_eq_one_of_mem_spherical F (ha i)
  exact ((T).leviHalfModulus_eq_one _ _).mpr ((T).normOneLevi_le_ker_leviModulus _ hNorm)

private theorem integral_of_spherical (a : M) (ha : ∀ i, a i ∈ sphericalOpenSubgroup F (m i)) :
    ∀ i, a i ∈ integralGL F.Carrier ((B).size i) := fun i => by
  have hi : a i ∈ (sphericalOpenSubgroup F (m i)).toSubgroup := ha i
  rwa [sphericalOpenSubgroup_eq_integralGL] at hi

private theorem leviEmbedding_mem_spherical (a : M)
    (ha : ∀ i, a i ∈ sphericalOpenSubgroup F (m i)) :
    (B).leviEmbedding F.Carrier a ∈ sphericalOpenSubgroup F t := by
  have hK : (B).leviEmbedding F.Carrier a ∈ (sphericalOpenSubgroup F t).toSubgroup := by
    rw [sphericalOpenSubgroup_eq_integralGL]
    exact (leviEmbedding_mem_integralGL_iff B a).mpr (integral_of_spherical F h a ha)
  exact hK

/-- The normalized constant term of a spherical test along a standard block parabolic,
the half modulus times the integral over the upper radical, is a finite sum of products of
spherical tests on the Levi blocks. -/
def SphericalBlockConstantTermExpansionStatement (f : SphericalHeckeAlgebra F t) : Prop :=
  ∃ (N : ℕ) (α : Fin N → ∀ i : Fin k, SphericalHeckeAlgebra F (m i)),
    ∀ L : M, ((T).leviHalfModulus B L : ℂ) *
      (∫ u : U, f (parabolicProduct B (L, u)).val
        ∂(orbitalDescentRadicalHaar (E := F.Carrier) B)) = ∑ j, ∏ i, α j i (L i)

set_option maxHeartbeats 1600000 in
theorem sphericalBlockConstantTermExpansion (f : SphericalHeckeAlgebra F t) :
    SphericalBlockConstantTermExpansionStatement F h f := by
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  let δ := (T).leviHalfModulus B
  let μU := orbitalDescentRadicalHaar (E := F.Carrier) B
  let f₀ := (Hecke.HeckeAlgebra.Corner.toBiInvariant (sphericalHaar F t)
    (sphericalOpenSubgroup F t) (sphericalOpenSubgroup_isCompact F t) f).val
  let fP := Hecke.TestFunction.pullback (parabolicProductHomeomorph B)
    (f₀.restrictClosed ((B).isClosed_parabolic F.Carrier))
  let A : SchwartzBruhat M := fP.partialIntegral μU
  let Φ : SchwartzBruhat M := ⟨fun L => (δ L : ℂ) * A L,
    (isLocallyConstant_blockLeviHalfModulus F h).comp₂ A.locallyConstant (· * ·),
    A.hasCompactSupport.mul_left⟩
  have hΦ (L : M) : Φ L = (δ L : ℂ) * ∫ u, f (parabolicProduct B (L, u)).val ∂μU := rfl
  have hLeft (a L : M) (ha : ∀ i, a i ∈ sphericalOpenSubgroup F (m i)) :
      Φ (a * L) = Φ L := by
    rw [hΦ, hΦ, map_mul, leviHalfModulus_eq_one_of_spherical F h a ha, one_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have hp : (parabolicProduct B (a * L, u)).val =
        (B).leviEmbedding F.Carrier a * (parabolicProduct B (L, u)).val := by
      simp only [coe_parabolicProduct, map_mul, mul_assoc]
    exact (congrArg (fun g => f g) hp).trans (Hecke.HeckeAlgebra.Corner.leftInvariant _ _ _ f
      ⟨_, leviEmbedding_mem_spherical F h a ha⟩ _)
  have hRight (a L : M) (ha : ∀ i, a i ∈ sphericalOpenSubgroup F (m i)) :
      Φ (L * a) = Φ L := by
    rw [hΦ, hΦ, map_mul, leviHalfModulus_eq_one_of_spherical F h a ha, mul_one]
    congr 1
    let φ := radicalConj F h a
    have hCont : Continuous (fun u : U => f (parabolicProduct B (L, u)).val) :=
      f₀.continuous.comp (continuous_subtype_val.comp
        ((continuous_parabolicProduct B).comp (continuous_const.prodMk continuous_id)))
    calc
      _ = ∫ u, f (parabolicProduct B (L, φ u)).val ∂μU := by
        refine integral_congr_ae (ae_of_all _ fun u => ?_)
        have hp : (parabolicProduct B (L * a, u)).val =
            (parabolicProduct B (L, φ u)).val * (B).leviEmbedding F.Carrier a := by
          simp only [coe_parabolicProduct, map_mul]
          change _ = _ * ((B).leviEmbedding F.Carrier a * u.val *
            ((B).leviEmbedding F.Carrier a)⁻¹) * _
          group
        exact (congrArg (fun g => f g) hp).trans (Hecke.HeckeAlgebra.Corner.rightInvariant _ _ _ f
          ⟨_, leviEmbedding_mem_spherical F h a ha⟩ _)
      _ = ∫ u, f (parabolicProduct B (L, u)).val ∂(μU.map φ) :=
        (integral_map φ.continuous.measurable.aemeasurable hCont.aestronglyMeasurable).symm
      _ = _ := by rw [map_radicalConj F h a (integral_of_spherical F h a ha)]
  let K' (i : Fin k) : Subgroup (GeneralLinear (m i + 1) F.Carrier) :=
    (sphericalOpenSubgroup F (m i)).toSubgroup
  have hbi : (Φ : SchwartzBruhat (∀ i : Fin k, GeneralLinear (m i + 1) F.Carrier)) ∈
      Hecke.TestFunction.biInvariant (Subgroup.pi Set.univ K') (Subgroup.pi Set.univ K') :=
    ⟨fun q L => hLeft q.val L (fun i => q.property i (Set.mem_univ i)),
      fun q L => hRight q.val L (fun i => q.property i (Set.mem_univ i))⟩
  obtain ⟨N, α, hα⟩ := Hecke.TestFunction.biInvariantPiTensorExpansion (n := k) hk _ hbi
  refine ⟨N, fun j i => (Hecke.HeckeAlgebra.Corner.toBiInvariant (sphericalHaar F (m i))
    (sphericalOpenSubgroup F (m i)) (sphericalOpenSubgroup_isCompact F (m i))).symm (α j i),
    fun L => (hΦ L).symm.trans ?_⟩
  exact hα L

/-- A spherical test has a finite family of spherical block tests whose block Satake values
compute each of its ambient Satake values. -/
theorem exists_blockSatakeExpansion (f : SphericalHeckeAlgebra F t) :
    ∃ (N : ℕ) (α : Fin N → ∀ i : Fin k, SphericalHeckeAlgebra F (m i)),
      ∀ (z : Fin (t + 1) → ℂˣ) (ω : SphericalHeckeAlgebra F t →ₐ[ℂ] ℂ)
        (ωM : ∀ i : Fin k, SphericalHeckeAlgebra F (m i) →ₐ[ℂ] ℂ),
        IsSatakeCharacter F t (Eigenvalues.ofTuple z) ω →
        (∀ i, IsSatakeCharacter F (m i)
          (Eigenvalues.ofTuple (fun a => z ((B).index i a))) (ωM i)) →
        ω f = ∑ j, ∏ i, ωM i (α j i) := by
  obtain ⟨N, α, hα⟩ := sphericalBlockConstantTermExpansion F h f
  exact ⟨N, α, fun z ω ωM hω hωM =>
    satakeBlockConstantTerm.{u, 0} F h f z ω ωM hω hωM (Fin N) α hα⟩

end Langlands.BaseChange
