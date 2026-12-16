import Langlands.Covering.KazhdanPatterson.KPSectionCartanTrace
import Langlands.Covering.KazhdanPatterson.KPSectionFiniteTrace
import Langlands.BaseChange.UnramifiedWeylJacquetSupport.Characters
import Langlands.Representation.Unramified.SphericalFixedLineProof

/-! # Ordinary principal series and the spherical Cartan sum -/

noncomputable section
set_option maxHeartbeats 3000000
namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa Multiplicative ValuativeRel Conductor
open Correspondence Langlands.Unramified PadicField.TopologicalData BaseChange CharZeroLocalField
open _root_.MeasureTheory Hecke Hecke.TestFunction HarmonicAnalysis HarmonicAnalysis.Distribution
open Langlands.Unramified.SphericalExistence
open scoped Classical

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p) {r : ℕ}
  {ϖ : E.Carrierˣ} (hϖ : IsUniformizingElement (valuation E.Carrier) ϖ)
  (z : Fin (r+1) → ℂˣ)

local notation "F" => E.Carrier
local notation "G" => GeneralLinear (r+1) E.Carrier
local notation "B" => singletons (r + 1)
local notation "e₀" => RingEquiv.refl E.Carrier
local notation "M₀" => linearSphericalModel hϖ (kpTupleCentralCharacter E e₀ z)
    (kpTupleCentralCharacter_integral E e₀ continuous_id continuous_id z)
local notation "π₀" => principalSeriesOfTuple E z
local notation "K₀" => sphericalOpenSubgroup E r
local notation "V₀" => Induction.SmoothFunctions (BlockShape.parabolic (Correspondence.borelShape r) E.Carrier) (borelInducing E z)

def kpSectionLinearEval : V₀ →ₗ[ℂ] ℂ :=
  (PiTensorProduct.constantBaseRingEquiv (Fin (Correspondence.borelShape r).length) ℂ).toLinearMap.comp
    (evalAt E z 1)

theorem kpSectionLinearEval_eq_zero (x : fixedVectors (π₀) (sphericalSubgroup E r))
    (h : kpSectionLinearEval E z x = 0) : x = 0 := by
  apply eq_zero_of_eval_one E x
  apply (PiTensorProduct.constantBaseRingEquiv (Fin (Correspondence.borelShape r).length) ℂ).injective
  exact h.trans (map_zero _).symm

set_option backward.isDefEq.respectTransparency false in
theorem kpSectionLinearEval_translate (x : fixedVectors (π₀) (sphericalSubgroup E r)) (g : G) :
    kpSectionLinearEval E z ((π₀) g x) = (M₀).sphericalVector
      (kpLatticeCharacter z * (M₀).latticeModulus) g * kpSectionLinearEval E z x := by
  let M := M₀
  let w := kpLatticeCharacter z * M.latticeModulus
  have ho := ord_eq_one_of_isUniformizingElement hϖ
  have hw : w (ofAdd 1) = kpTupleCentralCharacter E e₀ z ϖ := by
    rw [MonoidHom.mul_apply, M.latticeModulus_one, mul_one, kpTupleCentralCharacter,
      kpTransportCharacter_apply_ord E e₀ continuous_id continuous_id _ ϖ ho, zpow_one]
  let l := GeneralLinear.Iwasawa.exponent hϖ g
  obtain ⟨u, hu, k, hk, hg⟩ := exists_eq_exponent hϖ g
  have he := M.sphericalVector_apply w hw ⟨u, hu⟩ (ofAdd l) 1 ⟨k, hk⟩
  rw [map_one, mul_one, map_one, one_mul] at he
  change M.sphericalVector w (u * torus ϖ l * k) = _ at he
  rw [← hg] at he
  let a := uniformizerDiagonal ϖ l
  let m : (Correspondence.borelShape r).Levi F := singletonLevi F a
  let U : (Correspondence.borelShape r).unipotentRadical F := upperUnipotentEquivRadical F ⟨u,hu⟩
  let P : (Correspondence.borelShape r).parabolic F := U.val * (Correspondence.borelShape r).leviInParabolic F m
  have hP : P.val = u * torus ϖ l := by
    change u * ((B).leviInParabolic F m).val = _
    rw [leviInParabolic_val, leviEmbedding_singletonLevi_eq_diagonalUnits]
    rfl
  have hproj : (Correspondence.borelShape r).leviProjection F P = m := by
    rw [map_mul, show (Correspondence.borelShape r).leviProjection F U.val = 1 from U.property, one_mul, leviProjection_section]
  have hcov := E.canonicalTopologicalData.normalizedProductInduced_covariant (Correspondence.borelShape r)
    (blockCharacters E z) x.val P 1
  rw [mul_one, hproj, WeylJacquet.blockTensor_eq_smul, smul_smul] at hcov
  have hc : WeylJacquet.borelCharacter E z m = kpLatticeCharacter z (ofAdd l) := by
    rw [WeylJacquet.borelCharacter_singletonLevi]
    apply Finset.prod_congr rfl
    intro i _
    change character E (z i) (ϖ ^ l i) = z i ^ l i
    rw [map_zpow, show character E (z i) ϖ = z i from
      (kpTransportCharacter_apply_ord E e₀ continuous_id continuous_id (z i) ϖ ho).trans (zpow_one _)]
  have hd : (M.latticeModulus (ofAdd l) : ℂ) =
      (E.canonicalTopologicalData.leviHalfModulus (B) m : ℂ) := by
    rw [M.latticeModulus_eq_diagonal ho, show M.n = 1 from rfl, pow_one,
      kpDiagonalHalfModulus_eq_sqrt_leviModulus, E.canonicalTopologicalData.leviHalfModulus_apply]
    rfl
  change kpSectionLinearEval E z ((π₀) g x) = M.sphericalVector w g * _
  rw [he, hg, map_mul, Module.End.mul_apply, show (π₀) k x = x.val from x.property ⟨k,hk⟩]
  unfold kpSectionLinearEval
  rw [LinearMap.comp_apply, LinearMap.comp_apply, evalAt_apply, evalAt_apply,
    eval_principalSeriesOfTuple, one_mul, ← hP, hcov, hc, map_smul, smul_eq_mul,
    MonoidHom.mul_apply, Units.val_mul, hd, mul_comm (kpLatticeCharacter z (ofAdd l) : ℂ)]
  rfl

open HeckeAlgebra.Corner (doubleCoset)

variable (b : SphericalDominantExponents r)
  [MeasurableSpace (GeneralLinear (r+1) E.Carrier)] [BorelSpace (GeneralLinear (r+1) E.Carrier)]
  (μ : Measure (GeneralLinear (r+1) E.Carrier)) [μ.IsHaarMeasure]

local notation "t₀" => diagonalUnits (uniformizerDiagonal ϖ (Subtype.val b))
local notation "hK₀" => sphericalOpenSubgroup_isCompact E r
local notation "c₀" => doubleCoset K₀ hK₀ μ t₀
local notation "A₀" => CoverSphericalModel.cartanSum M₀ b
    (kpLatticeCharacter z * CoverSphericalModel.latticeModulus M₀)

set_option backward.isDefEq.respectTransparency false in
/-- The normalized compact double coset acts through the linear Cartan sum. -/
theorem kpSectionPrincipalCartanAction (x : fixedVectors (π₀) (sphericalSubgroup E r)) :
    cornerAction μ (π₀) (isSmooth_principalSeriesOfTuple E z) (K₀) (hK₀) (c₀) x = (A₀) • x := by
  let M := M₀
  let w := kpLatticeCharacter z * M.latticeModulus
  let L := kpSectionLinearEval E z
  by_cases h : L x = 0
  · rw [kpSectionLinearEval_eq_zero E z x h, map_zero, smul_zero]
  let L' := (L x)⁻¹ • L
  have hx (g : G) : L' ((π₀) g x) = M.sphericalVector w g := by
    rw [LinearMap.smul_apply, show L ((π₀) g x) = M.sphericalVector w g * L x from
      kpSectionLinearEval_translate E hϖ z x g, smul_eq_mul, mul_comm _ (L x), inv_mul_cancel_left₀ h]
  have hi : M.κ.range = (K₀).toSubgroup := Subgroup.range_subtype _
  have hs := M.cartanSum_eq_finsum b (K₀) hi (π₀) x L' w hx
  have := finite_quotient_conjIntersectionSubgroup (K₀) (hK₀) (t₀)
  let := Fintype.ofFinite ((K₀) ⧸ conjIntersectionSubgroup (K₀) (t₀))
  change M.cartanSum b w = ∑ᶠ q : (K₀) ⧸ conjIntersectionSubgroup (K₀) (t₀),
    L' ((π₀) ((q.out : G) * (t₀)) x) at hs
  rw [finsum_eq_sum_of_fintype] at hs
  apply sub_eq_zero.mp
  apply kpSectionLinearEval_eq_zero E z
  apply (smul_right_injective ℂ (inv_ne_zero h))
  dsimp only
  rw [smul_zero]
  change L' (integratedAction μ (π₀) (isSmooth_principalSeriesOfTuple E z)
    ((μ.real ((K₀) : Set G) : ℂ)⁻¹ • doubleCosetIndicator (K₀) (hK₀) (t₀)) x -
    M.cartanSum b w • x.val) = 0
  have h1 : L' x = 1 := inv_mul_cancel₀ h
  rw [map_sub, map_smul (integratedAction ..), LinearMap.smul_apply _ _ x.val,
    integratedAction_doubleCosetIndicator_of_mem_fixedVectors μ (π₀)
      (isSmooth_principalSeriesOfTuple E z) (K₀) (hK₀) (t₀) x.property,
    smul_smul, show (μ.real ((K₀) : Set G) : ℂ)⁻¹ * ((μ ((K₀) : Set G)).toReal : ℂ) = 1 from
      inv_mul_cancel₀ (HeckeAlgebra.compactOpen_complex_mass_ne_zero μ (K₀) (hK₀)),
    one_smul, map_sum, map_smul, h1, smul_eq_mul, mul_one, hs, sub_self]

/-- The scalar on the ordinary principal series descends to every smooth subquotient. -/
theorem kpSectionSubquotientCartanAction {W : Type*} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (G) W) (hπ : IsSmooth π) (hq : IsSubquotientOf (π₀) π)
    (v : fixedVectors π (sphericalSubgroup E r)) :
    cornerAction μ π hπ (K₀) (hK₀) (c₀) v = (A₀) • v := by
  obtain ⟨S, f, hf⟩ := hq
  let ι := subrepresentationSubtype (π₀) S
  have hι : Function.Injective ι := subrepresentationSubtype_injective (π₀) S
  have hS := isSmooth_of_injective ι hι (isSmooth_principalSeriesOfTuple E z)
  obtain ⟨x, hx⟩ := exists_fixed_lift μ S.toRepresentation hS π hπ (K₀) (hK₀) f hf v
  have hi : Function.Injective (fixedVectorsMap ι (K₀).toSubgroup) := fun _ _ h =>
    Subtype.ext (hι (by exact congrArg (fun v : fixedVectors (π₀) (K₀).toSubgroup => v.val) h))
  have hs : cornerAction μ S.toRepresentation hS (K₀) (hK₀) (c₀) x = (A₀) • x := by
    apply hi
    rw [cornerAction_intertwiner μ S.toRepresentation hS (K₀) (hK₀)
      (isSmooth_principalSeriesOfTuple E z) ι, map_smul]
    exact kpSectionPrincipalCartanAction E hϖ z b μ _
  rw [← show fixedVectorsMap f (K₀).toSubgroup x = v from Subtype.ext hx,
    ← cornerAction_intertwiner μ S.toRepresentation hS (K₀) (hK₀) hπ f, hs, map_smul]
  rfl

open private distribution_eq_zero_of_fixed_subsingleton from Langlands.Covering.KazhdanPatterson.KPCellProjectionLevel

/-- Compact ordinary Cartan test including the diagonal half modulus. -/
def kpSectionLinearCartanTest (ϖ : E.Carrierˣ) (b : SphericalDominantExponents r) :
    SchwartzBruhat (GeneralLinear (r+1) E.Carrier) :=
  (kpDiagonalHalfModulus E.Carrier (uniformizerDiagonal ϖ b.val) : ℂ) •
    doubleCosetIndicator (K₀) (hK₀) (diagonalUnits (uniformizerDiagonal ϖ b.val))

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary Cartan distribution is the spherical mass times the same function
of the parameter as for the compact genuine Cartan test. -/
theorem kpSectionLinearCartanTrace (A : AutomorphicObject.{0,0} E r.succPNat) :
    Character.distribution μ A.obj.representation A.property.2 (kpSectionLinearCartanTest E ϖ b) =
      (μ.real ((K₀) : Set G) : ℂ) *
        kpSectionCartanSpectrum hϖ E e₀ continuous_id continuous_id b (kpCellLinearSpectrum E A) := by
  unfold kpSectionLinearCartanTest
  rw [map_smul, smul_eq_mul]
  cases H : kpCellLinearSpectrum E A with
  | none =>
    have hu : ¬ Nontrivial (fixedVectors A.obj.representation (K₀).toSubgroup) := by
      intro h
      obtain ⟨s, hs⟩ := sphericalSpectrumExistence p E r A (Submodule.nontrivial_iff_ne_bot.mp h)
      rw [(kpCellLinearSpectrum_eq_some E A s).mpr hs] at H
      contradiction
    rw [distribution_eq_zero_of_fixed_subsingleton μ _ _ (K := K₀)
      (doubleCosetIndicator_mem (K₀) (hK₀) (t₀)) hu, mul_zero]
    exact (mul_zero _).symm
  | some t =>
    let z := (Eigenvalues.ofTuple_surjective (r+1) t).choose
    have hz : Eigenvalues.ofTuple z = t := (Eigenvalues.ofTuple_surjective (r+1) t).choose_spec
    obtain ⟨a, ha, hs⟩ := (kpCellLinearSpectrum_eq_some E A t).mp H
    obtain ⟨Y, hy⟩ := sphericalConstituentExistence p E r z
    obtain ⟨e⟩ := sphericalConstituentUniqueness p E r a z (ha.trans hz.symm) A Y hs hy
    have hc := (isSphericalConstituent_iff_of_equiv E z e).mpr hy
    have hd := sphericalFixedLine p E r A hc.1
    have := Submodule.nontrivial_iff_ne_bot.mpr hc.1
    obtain ⟨v, hv⟩ := exists_ne (0 : fixedVectors A.obj.representation (sphericalSubgroup E r))
    have hχ := (cornerAction_eq_distribution_smul μ A.obj.representation A.property.2
      (K₀) (hK₀) hd (c₀) v).symm.trans (kpSectionSubquotientCartanAction E hϖ z b μ
        A.obj.representation A.obj.isSmooth hc.2 v)
    have he := smul_left_injective ℂ hv hχ
    rw [kpDistribution_doubleCosetIndicator μ _ _ (K₀) (hK₀) hd, mul_left_comm]
    exact congrArg (fun d : ℂ => (μ.real ((K₀) : Set G) : ℂ) *
      ((kpDiagonalHalfModulus F (uniformizerDiagonal ϖ b.val) : ℂ) * d)) he

end Langlands.KazhdanPatterson
