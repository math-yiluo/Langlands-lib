import Langlands.Representation.RealReductive.InvariantIntegralRegularityStatement
import Langlands.Representation.RealReductive.RegularOrbitalWeightIntegrableStatement
import Langlands.Representation.RealReductive.RegularCartanIncidence
import Langlands.Representation.RealReductive.CartanSubgroupRegular
import Langlands.Representation.RealReductive.CartanRootMultiplicity
import Langlands.Representation.RealReductive.CartanRegularCurve
import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientBound
import Langlands.Representation.RealReductive.InnerTypeConnectedProof
import Langlands.Representation.RealReductive.ZeroGroupHaar
import Langlands.Representation.RealReductive.OrbitDirectionalSmooth
import Langlands.Representation.RealReductive.SliceSchwartzTest
import Langlands.Analysis.Local.QuotientOrbitalInStages
import Langlands.Analysis.Local.QuotientMeasureExistence
import Mathlib.MeasureTheory.Group.ModularCharacter

/-!
# Absolute convergence of the orbital integrals of Schwartz functions at regular points

For a Cartan subalgebra `𝔥` with Cartan subgroup `H` and a regular element `γ ∈ H`, the orbital
integral `∫_{H\⁰G} f(x⁻¹ γ x) dẋ` of a Harish-Chandra Schwartz function `f` converges
absolutely, granted the convergence of the orbital integrals of the weights
`Ξ (1 + σ)^{-r}` on `Z₀(γ)\⁰G` (`RegularOrbitalWeightIntegrableStatement`). The integral over
`H\⁰G` is computed in stages over the finite coset space `H\Z₀(γ)`.

The module also records three facts used on the way: a smooth function on `⁰G` is continuous,
a Schwartz function is bounded by a multiple of `Ξ (1 + σ)^{-r}`, and a locally compact
second countable group with a closed abelian subgroup of finite index is unimodular.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration Topology
open Langlands.TraceFormula (twistedCentralizer twistedOrbitFunction twistedCentralizer_id
  mem_twistedCentralizer)
open scoped ContDiff ENNReal NNReal Manifold

namespace Langlands.RealReductive

universe u v

/-! ### Unimodularity from an abelian subgroup of finite index -/

section Unimodular

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ]
  [LocallyCompactSpace Γ] [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ]

/-- **Unimodularity from an abelian subgroup of finite index**: a Haar measure on a locally
compact second countable group with a closed abelian subgroup `H` of finite index is right
invariant. The subgroup `H` is open, so a compact neighbourhood `K ⊆ H` of `1` has finite
positive measure, and `K h = h K` for `h ∈ H` shows that the modular character is `1` on `H`;
a power of every element lies in `H`. -/
theorem isMulRightInvariant_of_finiteIndex_of_comm (H : Subgroup Γ) [H.FiniteIndex]
    (hHc : IsClosed (H : Set Γ)) (hcomm : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x)
    (μ : Measure Γ) [μ.IsHaarMeasure] : IsMulRightInvariant μ := by
  have hmap : ∀ g : Γ, map (· * g) μ = modularCharacter g • μ := fun g => by
    change map (· * g) μ = modularCharacterFun g • μ
    rw [modularCharacterFun_eq_haarScalarFactor μ g]
    exact isMulLeftInvariant_eq_smul _ μ
  have hHo : IsOpen (H : Set Γ) := H.isOpen_of_isClosed_of_finiteIndex hHc
  have hH1 : ∀ h ∈ H, modularCharacter h = 1 := by
    intro h hh
    obtain ⟨K, hKc, hK1, hKH⟩ := exists_compact_subset hHo H.one_mem
    have hpos : μ K ≠ 0 := (measure_pos_of_nonempty_interior μ ⟨1, hK1⟩).ne'
    have hfin : μ K ≠ ⊤ := hKc.measure_lt_top.ne
    have hKm : MeasurableSet K := hKc.isClosed.measurableSet
    have hS : (fun x => x * h⁻¹) ⁻¹' K = (fun x => h⁻¹ * x) ⁻¹' K := by
      ext x
      simp only [Set.mem_preimage]
      constructor
      · intro hx
        have hxH : x ∈ H := by simpa using H.mul_mem (hKH hx) hh
        rwa [hcomm _ (H.inv_mem hh) _ hxH]
      · intro hx
        have hxH : x ∈ H := by simpa using H.mul_mem hh (hKH hx)
        rwa [← hcomm _ (H.inv_mem hh) _ hxH]
    have key := congrArg (fun m : Measure Γ => m ((fun x => x * h⁻¹) ⁻¹' K)) (hmap h)
    rw [map_apply (measurable_mul_const h) ((measurable_mul_const h⁻¹) hKm),
      Set.preimage_preimage, Measure.smul_apply, hS, measure_preimage_mul] at key
    simp only [mul_inv_cancel_right, Set.preimage_id'] at key
    have h1 : ((modularCharacter h : ℝ≥0) : ℝ≥0∞) = 1 := by
      rw [ENNReal.smul_def, smul_eq_mul] at key
      exact (ENNReal.mul_eq_right hpos hfin).1 key.symm
    exact_mod_cast h1
  refine ⟨fun g => ?_⟩
  obtain ⟨n, hn, -, hgn⟩ := H.exists_pow_mem_of_index_ne_zero H.index_ne_zero_of_finite g
  have hpow : modularCharacter g ^ n = 1 := by rw [← map_pow, hH1 _ hgn]
  rw [hmap, (pow_eq_one_iff_of_nonneg (zero_le : 0 ≤ modularCharacter g) hn.ne').1 hpow, one_smul]

end Unimodular

namespace RealReductiveGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

local notation "Z₀" => twistedCentralizer (MonoidHom.id R.zeroGroup)

/-! ### Schwartz functions -/

section Normed

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

/-- A smooth function on `⁰G` (in the exponential charts) is continuous. -/
theorem continuous_of_isSmoothOnZeroGroup (hI : R.IsInnerType) {f : R.zeroGroup → ℂ}
    (hf : R.IsSmoothOnZeroGroup f) : Continuous f := by
  let S := R.zeroReductive hI
  let : ChartedSpace S.lieAlgebra R.zeroGroup := S.expChartedSpace
  have h : ContMDiff 𝓘(ℝ, S.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f := fun g =>
    S.contMDiffAt_iff_contDiffAt_mul_exp.mpr (hf g)
  exact h.continuous

/-- A Schwartz function is bounded by `ν_r(f) Ξ (1 + σ)^{-r}`, with `ν_r` the weighted
supremum of `f` itself. -/
theorem norm_le_of_schwartzSpace {d : R.IwasawaCoordinates} {f : R.zeroGroup → ℂ}
    (hf : R.schwartzSpace d f) {r : ℝ} (hr : 0 ≤ r) (g : R.zeroGroup) :
    ‖f g‖ ≤ (schwartzDerivativeSeminorm d [] [] r f).toReal *
      (sphericalXi d (g : G) * (1 + R.cartanLength (g : G)) ^ (-r)) :=
  HarishChandraSchwartz.norm_le_of_nu (fun _ => sphericalXi_pos d _)
    (fun _ => R.cartanLength_nonneg _) (hf.2 [] [] r hr).ne g

end Normed

/-! ### Orbital measures at regular elements -/

/-- At a regular element `γ` of `⁰G` the centralizer `Z₀(γ)` is unimodular, so orbital
measure data exist: the Cartan subgroup of the centralizer `𝔥_γ` of `γ` is a closed abelian
subgroup of finite index of `Z₀(γ)`. -/
theorem nonempty_orbitalMeasureData (hR : R.IsConnectedRealPoints) (μ : Measure R.zeroGroup)
    [μ.IsHaarMeasure] {γ : R.zeroGroup} (hγ : R.IsRegular (γ : G)) :
    Nonempty (OrbitalMeasureData μ γ) := by
  have hI : R.IsInnerType := connectedRealPointsInnerType _ _ R hR
  have : LocallyCompactSpace R.zeroGroup := R.locallyCompactSpace_zeroGroup
  have : SecondCountableTopology R.zeroGroup := R.secondCountableTopology_zeroGroup
  have : T2Space G := R.t2Space
  have : IsMulRightInvariant μ := R.isMulRightInvariant_zeroGroup_haar hI μ
  have hZc : IsClosed ((Z₀ γ : Subgroup R.zeroGroup) : Set R.zeroGroup) := by
    rw [twistedCentralizer_id]
    exact Set.isClosed_centralizer _
  have : LocallyCompactSpace (Z₀ γ) := hZc.locallyCompactSpace
  have : SecondCountableTopology (Z₀ γ) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  let hγ𝔥 := R.isCartanSubalgebra_fixedSubalgebra_of_isRegular hR hγ
  let H' := (R.cartanSubgroup (R.fixedSubalgebra (γ : G))).subgroupOf (Z₀ γ)
  have hfi : H'.FiniteIndex := ⟨by
    change ((R.cartanSubgroup (R.fixedSubalgebra (γ : G))).subgroupOf (Z₀ γ)).index ≠ 0
    rw [twistedCentralizer_id]
    exact R.relIndex_cartanSubgroup_fixedSubalgebra_ne_zero hR hγ⟩
  have hH'c : IsClosed (H' : Set (Z₀ γ)) := by
    rw [Subgroup.coe_subgroupOf]
    exact (R.isClosed_cartanSubgroup _).preimage continuous_subtype_val
  have hcomm : ∀ x ∈ H', ∀ y ∈ H', x * y = y * x := fun x hx y hy =>
    Subtype.ext (R.commute_of_mem_cartanSubgroup hR hγ𝔥 (Subgroup.mem_subgroupOf.1 hx)
      (Subgroup.mem_subgroupOf.1 hy)).eq
  let μZ : Measure (Z₀ γ) := haar
  have : IsMulRightInvariant μZ := isMulRightInvariant_of_finiteIndex_of_comm H' hH'c hcomm μZ
  obtain ⟨ν, hν⟩ := compatibleMeasureExists (Z₀ γ) hZc μ μZ
  exact ⟨⟨μZ, ν, hν⟩⟩

/-! ### Convergence -/

/-- **Absolute convergence of the orbital integral at a regular element of a Cartan
subgroup**: for `f` in the Schwartz space and `γ ∈ H` regular, `ẋ ↦ f(x⁻¹ γ x)` is integrable
on `H\⁰G`, given the convergence of the orbital integrals of the weights `Ξ (1 + σ)^{-r}`.
The integral over `H\⁰G` is the integral over `Z₀(γ)\⁰G` of the integral over the finite
space `H\Z₀(γ)`, on which the integrand is constant. -/
theorem integrable_centralizingOrbitFunction_of_isRegular (hR : R.IsConnectedRealPoints)
    (h0 : RegularOrbitalWeightIntegrableStatement R) {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
    (hh : R.IsCartanSubalgebra 𝔥) (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup)
    [μ.IsHaarMeasure] (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure]
    [IsMulRightInvariant μH] (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥)))
    (hc : IsCompatible (R.cartanSubgroup 𝔥) μ μH ν) {f : R.zeroGroup → ℂ}
    (hf : R.schwartzSpace d f) {γ : R.zeroGroup} (hγH : γ ∈ R.cartanSubgroup 𝔥)
    (hγ : R.IsRegular (γ : G)) :
    Integrable (centralizingOrbitFunction (R.cartanSubgroup 𝔥) γ f) ν := by
  have hI : R.IsInnerType := connectedRealPointsInnerType _ _ R hR
  have : LocallyCompactSpace R.zeroGroup := R.locallyCompactSpace_zeroGroup
  have : SecondCountableTopology R.zeroGroup := R.secondCountableTopology_zeroGroup
  have : T2Space G := R.t2Space
  have : IsMulRightInvariant μ := R.isMulRightInvariant_zeroGroup_haar hI μ
  obtain ⟨r, hr, hint⟩ := h0 hI d μ inferInstance γ hγ
  obtain ⟨m⟩ := nonempty_orbitalMeasureData hR μ hγ
  have := m.haar
  have := m.rightInvariant
  have hfc : Continuous f := continuous_of_isSmoothOnZeroGroup hI hf.1
  have hfo : Integrable (twistedOrbitFunction (MonoidHom.id R.zeroGroup) γ f) m.quotient :=
    integrable_twistedOrbitFunction_of_norm_le hfc (norm_le_of_schwartzSpace hf hr) (hint m)
  -- the stages `H ≤ Z₀(γ) ≤ ⁰G`
  have hcomm : ∀ x ∈ R.cartanSubgroup 𝔥, ∀ y ∈ R.cartanSubgroup 𝔥, x * y = y * x :=
    fun x hx y hy => (R.commute_of_mem_cartanSubgroup hR hh hx hy).eq
  have hHγ : R.cartanSubgroup 𝔥 ≤ Subgroup.centralizer {γ} := fun x hx => by
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact (hcomm _ hγH _ hx).symm
  have hZH : R.cartanSubgroup 𝔥 ≤ Z₀ γ := by
    rw [twistedCentralizer_id]
    exact hHγ
  have hHc : IsClosed (R.cartanSubgroup 𝔥 : Set R.zeroGroup) := R.isClosed_cartanSubgroup 𝔥
  have hZc : IsClosed ((Z₀ γ : Subgroup R.zeroGroup) : Set R.zeroGroup) := by
    rw [twistedCentralizer_id]
    exact Set.isClosed_centralizer _
  have : LocallyCompactSpace (R.cartanSubgroup 𝔥) := hHc.locallyCompactSpace
  have : SecondCountableTopology (R.cartanSubgroup 𝔥) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : LocallyCompactSpace (Z₀ γ) := hZc.locallyCompactSpace
  have : SecondCountableTopology (Z₀ γ) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  -- the measure on `H` as a subgroup of `Z₀(γ)`
  let e := HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hZH
  let μZH : Measure ((R.cartanSubgroup 𝔥).subgroupOf (Z₀ γ)) := map e.symm μH
  have he : Measurable (e : (R.cartanSubgroup 𝔥).subgroupOf (Z₀ γ) → R.cartanSubgroup 𝔥) :=
    e.continuous.measurable
  have hes : Measurable (e.symm : R.cartanSubgroup 𝔥 → (R.cartanSubgroup 𝔥).subgroupOf (Z₀ γ)) :=
    e.symm.continuous.measurable
  have hμZ : map e μZH = μH := by
    rw [map_map he hes]
    have hid : (e : (R.cartanSubgroup 𝔥).subgroupOf (Z₀ γ) → R.cartanSubgroup 𝔥) ∘ e.symm =
        id := funext fun x => e.apply_symm_apply x
    rw [hid, map_id]
  have : IsMulRightInvariant μZH := ⟨fun g => by
    rw [map_map (measurable_mul_const g) hes]
    have hcomp : (· * g) ∘ (e.symm : R.cartanSubgroup 𝔥 → (R.cartanSubgroup 𝔥).subgroupOf (Z₀ γ)) =
        e.symm ∘ (· * e g) := by
      funext x
      simp [map_mul]
    rw [hcomp, ← map_map hes (measurable_mul_const _), map_mul_right_eq_self]⟩
  have hZHc : IsClosed (((R.cartanSubgroup 𝔥).subgroupOf (Z₀ γ) : Subgroup (Z₀ γ)) :
      Set (Z₀ γ)) := by
    rw [Subgroup.coe_subgroupOf]
    exact hHc.preimage continuous_subtype_val
  have : LocallyCompactSpace ((R.cartanSubgroup 𝔥).subgroupOf (Z₀ γ)) :=
    hZHc.locallyCompactSpace
  have : SecondCountableTopology ((R.cartanSubgroup 𝔥).subgroupOf (Z₀ γ)) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  let : MeasurableSpace (LeftQuotient ((R.cartanSubgroup 𝔥).subgroupOf (Z₀ γ))) := borel _
  have : BorelSpace (LeftQuotient ((R.cartanSubgroup 𝔥).subgroupOf (Z₀ γ))) := ⟨rfl⟩
  obtain ⟨νZH, hνZH⟩ := compatibleMeasureExists _ hZHc m.centralizer μZH
  -- `H\Z₀(γ)` is finite
  have hfi : ((R.cartanSubgroup 𝔥).subgroupOf (Z₀ γ)).FiniteIndex := ⟨by
    rw [R.eq_fixedSubalgebra_of_mem_cartanSubgroup hR hγ hh hγH, twistedCentralizer_id]
    exact R.relIndex_cartanSubgroup_fixedSubalgebra_ne_zero hR hγ⟩
  have : Finite (LeftQuotient ((R.cartanSubgroup 𝔥).subgroupOf (Z₀ γ))) :=
    Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel _).symm
  have := hνZH.regular
  have hνfin : νZH Set.univ < ⊤ := isCompact_univ.measure_lt_top
  -- the integrand on `H\⁰G` and its fibre integrals
  have hF : StronglyMeasurable (centralizingOrbitFunction (R.cartanSubgroup 𝔥) γ f) := by
    refine Continuous.stronglyMeasurable ?_
    rw [centralizingOrbitFunction, dite_eq_left hHγ]
    exact continuous_quot_lift _ (hfc.comp ((continuous_inv.mul continuous_const).mul
      continuous_id))
  let A : LeftQuotient (Z₀ γ) → ℝ≥0∞ := fun p =>
    νZH Set.univ * ‖twistedOrbitFunction (MonoidHom.id R.zeroGroup) γ f p‖ₑ
  have hA : ∀ g, A (leftQuotientMap (Z₀ γ) g) = ∫⁻ q,
      ‖centralizingOrbitFunction (R.cartanSubgroup 𝔥) γ f
        (relativeLeftQuotientMap (R.cartanSubgroup 𝔥) (Z₀ γ) g q)‖ₑ ∂νZH := by
    intro g
    have hconst : ∀ q, centralizingOrbitFunction (R.cartanSubgroup 𝔥) γ f
        (relativeLeftQuotientMap (R.cartanSubgroup 𝔥) (Z₀ γ) g q) = f (g⁻¹ * γ * g) := by
      intro q
      induction q using Quotient.inductionOn with
      | h z =>
        change centralizingOrbitFunction (R.cartanSubgroup 𝔥) γ f
          (Quotient.mk _ ((z : R.zeroGroup) * g)) = _
        rw [centralizingOrbitFunction_mk hHγ]
        have hz : (z : R.zeroGroup)⁻¹ * γ * (z : R.zeroGroup) = γ := z.2
        congr 1
        calc ((z : R.zeroGroup) * g)⁻¹ * γ * ((z : R.zeroGroup) * g) =
            g⁻¹ * ((z : R.zeroGroup)⁻¹ * γ * (z : R.zeroGroup)) * g := by group
          _ = g⁻¹ * γ * g := by rw [hz]
    simp_rw [hconst, lintegral_const]
    change νZH Set.univ * ‖f (g⁻¹ * γ * g)‖ₑ = _
    rw [mul_comm]
  rw [hc.integrable_in_stages_iff hHc hZc hZH hμZ m.compatible hνZH _ hF A hA,
    lintegral_const_mul' _ _ hνfin.ne]
  exact ENNReal.mul_lt_top hνfin hfo.2

/-- **Clause (a), convergence**: the orbital integral defining the invariant integral
converges absolutely at the regular points of the ρ-cover of a θ-stable Cartan subalgebra. -/
theorem integrable_centralizingOrbitFunction_of_mem_rhoCoverRegularSet
    (hR : R.IsConnectedRealPoints) (h0 : RegularOrbitalWeightIntegrableStatement R)
    {𝔥 : LieSubalgebra ℝ R.lieAlgebra} (hh : R.IsThetaStableCartan 𝔥)
    {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔥 P) (d : R.IwasawaCoordinates)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (μH : Measure (R.cartanSubgroup 𝔥))
    [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥)))
    (hc : IsCompatible (R.cartanSubgroup 𝔥) μ μH ν) {f : R.zeroGroup → ℂ}
    (hf : R.schwartzSpace d f) {x : R.rhoCover 𝔥 P} (hx : x ∈ R.rhoCoverRegularSet 𝔥 P) :
    Integrable (centralizingOrbitFunction (R.cartanSubgroup 𝔥)
      ((x : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup) f) ν :=
  integrable_centralizingOrbitFunction_of_isRegular hR h0 hh.1 d μ μH ν hc hf
    (x : R.cartanSubgroup 𝔥 × ℂˣ).1.2
    (isRegular_of_mem_rhoCoverRegularSet hR hh hP
      (fun _ hα => R.finrank_cartanRootSpace_eq_one hh hα) hx)

end RealReductiveGroup

end Langlands.RealReductive
