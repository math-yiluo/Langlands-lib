import Langlands.Endoscopy.LieKernel.CartanSaturationReduction
import Langlands.Endoscopy.LieKernel.WeylConcrete
import Langlands.Endoscopy.LieKernel.RegularProof
import Langlands.Endoscopy.LieKernel.OrbitalVariation
import Langlands.Endoscopy.LieKernel.CartansProof
import Langlands.GroupScheme.Lie.ReductiveLieAlgebraCharZero
import Langlands.GroupScheme.Lie.SubgroupEqualityProof
import Langlands.GroupScheme.AffineCartierSmoothProof

/-! # A bound on the quotient support from the volume of a Cartan saturation -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open MeasureTheory MulAction QuotientIntegration Filter _root_.Topology Set
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances
open scoped NNReal ENNReal

universe u

namespace CartanSaturation

/-- Compare the volume of a rectangle in the orbit chart with an upper bound on
its image. Only the parameter side of the rectangle needs to be measurable. -/
theorem rectangle {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (m : Measure X) (ν : Measure Y) [SFinite ν] (mZ : Measure Z)
    (ρ : X → ℝ≥0∞) (p : X × Y → Z) (hp : Measurable p) (n : ℕ) (I : Set Z)
    (hmap : ((m.withDensity ρ).prod ν).map p = (n : ℝ≥0∞) • mZ.restrict I)
    {B : Set X} {S : Set Y} {K : Set Z} (hB : MeasurableSet B)
    (hB₀ : 0 < m B) (hB₁ : m B < ∞) (himage : MapsTo p (B ×ˢ S) K)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hρ : ∀ b ∈ B, ρ b = ENNReal.ofReal (r * δ ^ 2))
    {C : ℝ≥0} (hK : mZ K ≤ (C : ℝ≥0∞) * ENNReal.ofReal δ * m B) :
    δ * ν.real S ≤ n * (C : ℝ) / r := by
  have hden : (m.withDensity ρ) B = ENNReal.ofReal (r * δ ^ 2) * m B := by
    rw [withDensity_apply ρ hB, ← setLIntegral_const]
    exact setLIntegral_congr_fun hB hρ
  have he : ENNReal.ofReal (r * δ ^ 2) * m B * ν S ≤
      (n : ℝ≥0∞) * ((C : ℝ≥0∞) * ENNReal.ofReal δ * m B) := by
    rw [← hden, ← Measure.prod_prod]
    have hsub : B ×ˢ S ⊆ p ⁻¹' K := fun _ hx => himage hx
    refine (measure_mono hsub).trans ((Measure.le_map_apply hp.aemeasurable K).trans ?_)
    rw [hmap, Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul_right ((Measure.restrict_le_self K).trans hK) _
  have hreal := ENNReal.toReal_mono (by finiteness) he
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal, ENNReal.toReal_ofReal hδ.le] at hreal
  have hm : 0 < (m B).toReal := ENNReal.toReal_pos hB₀.ne' hB₁.ne
  apply (le_div_iff₀ hr).mpr
  apply le_of_mul_le_mul_right _ (mul_pos hδ hm)
  change δ * (ν S).toReal * r * _ ≤ _
  convert hreal using 1 <;> ring

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {ψ : UnitaryAdditiveCharacter F}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- In characteristic zero the centralizer of a central Lie element is smooth with
full tangent space, hence equals the connected group. -/
theorem fixes_center (hG : IsConnectedReductive G) (g : rationalPoints G)
    (c : Space G) (hc : c ∈ LieAlgebra.center F (Space G)) : conjugation G g c = c := by
  let := hG.smooth
  let := hG.connectedSpace
  have ht : Lie.elementCentralizer G c.toMul = ⊤ := by
    obtain ⟨H, i, hi, hclosed⟩ := Lie.elementCentralizer_isClosedRepresentable G c.toMul
    let : IsClosedImmersion i.hom.hom.left := hclosed
    let : IsAffineHom H.X.hom := hclosed.isAffineHom
    let : LocallyOfFiniteType H.X.hom := by
      rw [← Over.w i.hom.hom]
      infer_instance
    let : Smooth H.X.hom := affineCartierSmooth F H inferInstance inferInstance
    have hr : LinearMap.range (Lie.targetMapLinear i F) = ⊤ := by
      rw [← SubgroupFunctor.lie_eq_range _ F i hi]
      apply top_unique
      intro y _
      exact Lie.mem_elementCentralizerLie_of_lie_eq_zero G c y (by
        rw [← lie_skew, hc y, neg_zero])
    refine hi.2.symm.trans ?_
    apply lieSubgroupEquality F G H i hclosed
    intro y
    obtain ⟨z, hz⟩ := LinearMap.range_eq_top.mp hr (Additive.ofMul y)
    exact ⟨z.toMul, congrArg (fun w => w.toMul.val) hz⟩
  change g • c = c
  apply mem_stabilizer_iff.mp
  rw [stabilizer_eq_elementCentralizer G, ht]
  exact Subgroup.mem_top _

/-- Enlarge one parameter to a small open patch, preserving both the generic
condition and containment of the image of the compact quotient set. -/
theorem patch {x : Space G} (hx : Regular G x) (P : Kernel G ψ)
    {v : Cartan G x} (hv : v ∈ WeylFibres.generic x)
    {K : Set (Space G)} (hK : IsOpen K) {S : Set (LeftQuotient (torus G x))}
    (hS : IsCompact S) (hsub : ∀ q ∈ S, WeylFibres.orb hx (v, q) ∈ K) :
    ∃ B : Set (Cartan G x), IsOpen B ∧ 0 < P.dZ x B ∧ P.dZ x B < ∞ ∧
      (∀ b ∈ B, b ∈ WeylFibres.generic x ∧
        lieDiscriminantFactor F b.val = lieDiscriminantFactor F v.val) ∧
      MapsTo (WeylFibres.orb hx) (B ×ˢ S) K := by
  obtain ⟨_, _⟩ := space_t2_locallyCompact (G := G)
  have : LocallyCompactSpace (Cartan G x) :=
    (CartanExponentialProof.cartan_closed x).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : (P.dZ x).IsAddHaarMeasure := (WeylConcrete.isAddHaarMeasure_dZ_dQ P hx).1
  obtain ⟨A, hAc, hAv⟩ := exists_compact_mem_nhds v
  have hprod : ∀ᶠ b in 𝓝 v, ∀ q ∈ S, WeylFibres.orb hx (b, q) ∈ K := by
    refine hS.eventually_forall_of_forall_eventually fun q hq => ?_
    exact ((WeylFibres.continuous_orb hx).tendsto (v,q)).eventually
      (hK.eventually_mem (hsub q hq))
  have hgen : ∀ᶠ b in 𝓝 v, b ∈ WeylFibres.generic x :=
    (WeylFibres.isOpen_generic hx).eventually_mem hv
  have hev := (hgen.and (WeylConcrete.eventually_lieDiscriminantFactor_eq hx hv)).and hprod
  obtain ⟨B, hB, hBo, hvB⟩ := mem_nhds_iff.mp (inter_mem hev hAv)
  refine ⟨B, hBo, hBo.measure_pos _ ⟨v, hvB⟩,
    (measure_mono (show B ⊆ A from fun b hb => (hB hb).2)).trans_lt hAc.measure_lt_top,
    fun b hb => (hB hb).1.1, ?_⟩
  rintro ⟨b,q⟩ ⟨hb,hq⟩
  exact (hB hb).1.2 q hq

/-- For a fixed Cartan and a fixed compact open set, the volume bound gives a
uniform bound on the half-discriminant times the quotient measure of a fibre. -/
theorem fibre_bound (hvol : CartanSaturationStatement.{u,u}) (hG : IsConnectedReductive G)
    (P : Kernel G ψ) (N : P.Normalization) {x : Space G} (hx : Regular G x)
    {K : Set (Space G)} (hKo : IsOpen K) (hKc : IsCompact K) :
    ∃ D : ℝ, ∀ v ∈ WeylFibres.generic x, ∀ S : Set (LeftQuotient (torus G x)),
      IsCompact S → (∀ q ∈ S, WeylFibres.orb hx (v,q) ∈ K) →
      lieDiscriminantFactor F v.val * (P.measures x hx).ν.real S ≤ D := by
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : FiniteDimensional F (Space G) := Lie.finiteDimensional_lieKernel G
  have : LieAlgebra.HasCentralRadical F (Space G) := Lie.hasCentralRadical_of_isConnectedReductive G hG
  have : P.dx.IsAddHaarMeasure := by
    have := IsModuleTopology.isTopologicalAddGroup F (Space G)
    have := locallyCompactSpace_of_finiteDimensional F (Space G)
    have := secondCountableTopology_of_finiteDimensional F (Space G)
    have := compactOpenExhaustion_of_finiteDimensional F (Space G)
    exact isAddHaarMeasure_selfDualMeasure
      (isSelfDualBicharacter_pairingCharacter ψ P.pairing.symmetric P.pairing.nonsingular)
  have : (P.dZ x).IsAddHaarMeasure := (WeylConcrete.isAddHaarMeasure_dZ_dQ P hx).1
  have : SFinite (P.measures x hx).ν := sFinite_measures_ν _ _ _ _
  obtain ⟨C, hC⟩ := hvol (Cartan G x) (fun _ hu _ hw =>
    WeylCartanFacts.lie_eq_zero_of_mem_cartan hx hu hw) P.dx (P.dZ x) K hKc
  let r := N.b x / N.a
  have hr : 0 < r := div_pos (N.toralPositive x hx) N.positive
  refine ⟨weylOrder G x * (C : ℝ) / r, ?_⟩
  intro v hv S hS hsub
  obtain ⟨B, hBo, hB₀, hB₁, hgen, him⟩ := patch hx P hv hKo hS hsub
  have hδ := (WeylConcrete.exists_adRange_equiv hx (v := v) hv).1
  have hub := hC B hBo _ hδ fun b hb => hgen b hb
  have hw := (cartans G hG).2 x hx
  refine rectangle (P.dZ x) (P.measures x hx).ν P.dx
    (fun v => (WeylConcrete.cartanDensity N x v : ℝ≥0∞)) (WeylFibres.orb hx)
    (WeylFibres.measurable_orb hx) _ _ (WeylConcrete.map_orbit_cartan P N hx hw)
    hBo.measurableSet hB₀ hB₁ ?_ hr hδ ?_ hub
  · rintro ⟨b,q⟩ ⟨hb,hq⟩
    refine ⟨him (show (b,q) ∈ B ×ˢ S from ⟨hb,hq⟩), b, hb, ?_⟩
    induction q using Quotient.inductionOn with
    | h g => exact ⟨conjugation G g⁻¹, fixes_center hG g⁻¹, rfl⟩
  · intro b hb
    rw [WeylConcrete.cartanDensity, Set.indicator_of_mem (hgen b hb).1, (hgen b hb).2]
    rfl

/-- Use coherence to integrate over the fixed quotient, and bound the result by
the volume of the part of that quotient where the test is nonzero. -/
theorem test_bound (hvol : CartanSaturationStatement.{u,u}) (hG : IsConnectedReductive G)
    (P : Kernel G ψ) (hcoh : CoherentMeasures G P.dg P.measures)
    (f : SchwartzBruhat (Space G)) {x : Space G} (hx : Regular G x) :
    ∃ c : ℝ, ∀ y, Regular G y → torus G y = torus G x → ‖P.J y f‖ ≤ c := by
  obtain ⟨N⟩ := (RegularProof.regular.2 G hG ψ P hcoh).1
  obtain ⟨_, _⟩ := space_t2_locallyCompact (G := G)
  have : ContinuousSMul (rationalPoints G) (Space G) := RationalLie.adjoint_continuous G
  have : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  have := (P.measures x hx).compat.regular
  let K := Function.support f.val
  have hKo : IsOpen K := (f.locallyConstant.isClosed_fiber 0).isOpen_compl
  have hKc : IsCompact K := f.hasCompactSupport.isCompact.of_isClosed_subset
    (f.locallyConstant.isOpen_fiber 0).isClosed_compl (subset_tsupport _)
  obtain ⟨D, hD⟩ := fibre_bound hvol hG P N hx hKo hKc
  obtain ⟨M,hM⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨M * D, ?_⟩
  intro y hy ht
  have hcart := (WeylCartanFacts.cartan_eq_iff_torus_eq hx hy).mpr ht
  let v : Cartan G x := ⟨y, by rw [← hcart]; exact RegularLocal.mem_cartan_self y⟩
  have hv : v ∈ WeylFibres.generic x := hcart
  have hδ := (WeylConcrete.exists_adRange_equiv hx (v := v) hv).1
  let p : LeftQuotient (torus G x) → Space G := fun q => WeylFibres.orb hx (v, q)
  let S := p ⁻¹' K
  have hS : IsCompact S := by
    have he := RationalLie.closedOrbitEmbedding (rationalPoints G) y (isClosed_orbit_of_regular hG hy)
    have hp : p = (ActionOrbital.orbitFunction (rationalPoints G) y id) ∘
        (orbitQuotientCongr ht.symm) := by
      funext q
      induction q using Quotient.inductionOn with | h g => rfl
    unfold S
    rw [hp, preimage_comp]
    exact (orbitQuotientCongr ht.symm).isCompact_preimage.mpr (he.isCompact_preimage hKc)
  have heq : P.J y f = (lieDiscriminantFactor F v.val : ℂ) *
      ∫ q, f.val (p q) ∂(P.measures x hx).ν := by
    unfold Kernel.J
    rw [dite_eq_left hy, ActionOrbital.orbitalIntegral, P.measures_congr_ν hcoh hx hy ht.symm]
    rw [show (orbitQuotientCongr ht.symm : _ → _) =
      (orbitQuotientCongr ht.symm).toMeasurableEquiv from rfl, integral_map_equiv]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    induction q using Quotient.inductionOn with | h g => rfl
  have hb : ‖∫ q, f.val (p q) ∂(P.measures x hx).ν‖ ≤ M * (P.measures x hx).ν.real S := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) (fun q hq =>
      not_ne_iff.mp (show ¬ f.val (p q) ≠ 0 from hq))]
    exact norm_setIntegral_le_of_norm_le_const hS.measure_lt_top fun q _ => hM (p q)
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  refine (mul_le_mul_of_nonneg_left hb hδ.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hD v hv S hS (fun _ hq => hq)) hM₀

end CartanSaturation

/-- The intrinsic estimate for saturated sets implies local boundedness for the
prescribed coherent measures, including at singular elements of the Cartan. -/
theorem cartanSaturationReduction : CartanSaturationReductionStatement.{u} := by
  intro hvol F _ _ _ _ _ G _ _ hG ψ P hcoh f x hx H _
  obtain ⟨c,hc⟩ := CartanSaturation.test_bound hvol hG P hcoh f hx
  exact ⟨univ, univ_mem, c, fun y _ => hc y⟩

end Langlands.Endoscopy.LieKernel
