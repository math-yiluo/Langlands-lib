import Langlands.Representation.RealReductive.ConnectedWeylCartans
import Langlands.Representation.RealReductive.EllipticCartanPhase
import Langlands.Representation.RealReductive.FullSliceRegularCharacter
import Langlands.Representation.RealReductive.ZeroGroupHaar
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.Spherical
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Analysis.Local.QuotientNormalizingFunction

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration
open scoped Langlands.RealReductive

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
    [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) {t : LieSubalgebra ℝ R.lieAlgebra}

/-- The Cartan Haar measure used in the connected Weyl formula, with total mass one
when the Cartan subgroup is compact. -/
def weylCartanHaar (t : LieSubalgebra ℝ R.lieAlgebra) : Measure (R.cartanSubgroup t) := by
  classical
  let := R.locallyCompactSpace_zeroGroup
  let := (R.isClosed_cartanSubgroup t).locallyCompactSpace
  exact if h : CompactSpace (R.cartanSubgroup t) then
    HarishChandraSchwartz.normalizedHaar (R.cartanSubgroup t) else Measure.haar

theorem isHaarMeasure_weylCartanHaar (t : LieSubalgebra ℝ R.lieAlgebra) :
    (R.weylCartanHaar t).IsHaarMeasure := by
  let := R.locallyCompactSpace_zeroGroup
  let := (R.isClosed_cartanSubgroup t).locallyCompactSpace
  unfold weylCartanHaar
  split <;> infer_instance

theorem isProbabilityMeasure_weylCartanHaar (hI : R.IsInnerType) (ht : R.IsCompactCartan t) :
    IsProbabilityMeasure (R.weylCartanHaar t) := by
  have h : CompactSpace (R.cartanSubgroup t) :=
    isCompact_iff_compactSpace.mp (isCompact_cartanSubgroup_of_isEllipticCartan hI ht.isEllipticCartan)
  unfold weylCartanHaar
  rw [dite_eq_left h]
  infer_instance

variable [ConnectedSpace G]

theorem isMulRightInvariant_weylCartanHaar (ht : R.IsCartanSubalgebra t) :
    IsMulRightInvariant (R.weylCartanHaar t) := by
  have := R.isHaarMeasure_weylCartanHaar t
  refine ⟨fun g => ?_⟩
  have he : (fun x : R.cartanSubgroup t => x * g) = fun x => g * x := funext fun x =>
    Subtype.ext (R.commute_of_mem_cartanSubgroup_of_connected ht x.2 g.2).eq
  rw [he, map_mul_left_eq_self]

/-- Choose bi-invariant Cartan measures, probability on compact Cartans, and compatible
quotient measures simultaneously for the Weyl family. -/
theorem exists_weylCartanMeasures (hI : R.IsInnerType) {r : ℕ}
    {b : Fin r → LieSubalgebra ℝ R.lieAlgebra} (hb : R.IsWeylCartanFamily b)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] :
    ∃ (μH : ∀ i, Measure (R.cartanSubgroup (b i))) (_ : ∀ i, (μH i).IsHaarMeasure)
      (_ : ∀ i, IsMulRightInvariant (μH i)) (ν : ∀ i, Measure (LeftQuotient (R.cartanSubgroup (b i)))),
      (∀ i, IsCompatible (R.cartanSubgroup (b i)) μ (μH i) (ν i)) ∧
      ∀ i, R.IsCompactCartan (b i) → IsProbabilityMeasure (μH i) := by
  have : T2Space G := R.t2Space
  have := R.locallyCompactSpace_zeroGroup
  have := R.secondCountableTopology_zeroGroup
  have : IsMulRightInvariant μ := R.isMulRightInvariant_zeroGroup_haar hI μ
  have hRight (i : Fin r) : IsMulRightInvariant (R.weylCartanHaar (b i)) :=
    R.isMulRightInvariant_weylCartanHaar (hb.1 i).1
  have hq (i : Fin r) : ∃ ν, IsCompatible (R.cartanSubgroup (b i)) μ
      (R.weylCartanHaar (b i)) ν := by
    let H := R.cartanSubgroup (b i)
    have hHc : IsClosed (H : Set R.zeroGroup) := R.isClosed_cartanSubgroup (b i)
    have : LocallyCompactSpace H := hHc.locallyCompactSpace
    have : SecondCountableTopology H :=
      TopologicalSpace.Subtype.secondCountableTopology (H : Set R.zeroGroup)
    have : SecondCountableTopology (LeftQuotient H) :=
      Topology.IsOpenQuotientMap.secondCountableTopology (leftQuotient_isOpenQuotientMap H)
    have : T2Space (LeftQuotient H) := leftQuotient_t2Space H hHc
    have : LocallyCompactSpace (LeftQuotient H) := leftQuotient_locallyCompactSpace H
    have := R.isHaarMeasure_weylCartanHaar (b i)
    have := hRight i
    exact compatibleMeasureExists H hHc μ (R.weylCartanHaar (b i))
  choose ν hν using hq
  exact ⟨fun i => R.weylCartanHaar (b i), fun i => R.isHaarMeasure_weylCartanHaar (b i),
    hRight, ν, hν,
    fun _ ht => R.isProbabilityMeasure_weylCartanHaar hI ht⟩

/-- With probability Haar on the Cartan, the orbital integral at an exponential
is the integral over the full norm-one group in the identity limit. -/
theorem cartanOrbitalIntegral_exp_eq_full (h₀ : R.zeroGroup = ⊤) (ht : R.IsCompactCartan t)
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {η : Measure (R.cartanSubgroup t)}
    [IsProbabilityMeasure η] [IsMulRightInvariant η]
    {ν : Measure (LeftQuotient (R.cartanSubgroup t))}
    (hν : IsCompatible (R.cartanSubgroup t) μ η ν) (X : t)
    {f : G → ℂ} (hf : Continuous (fun x : R.zeroGroup => f (x : G))) :
    cartanOrbitalIntegral t ν ((R.fullSliceEquiv h₀).symm (R.exp X)) (fun x => f (x : G)) =
      ∫ x : R.zeroGroup, f ((x : G)⁻¹ * R.exp X * (x : G)) ∂μ := by
  let := R.t2Space
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  let y := (R.fullSliceEquiv h₀).symm (R.exp X)
  have hy : y ∈ R.cartanSubgroup t := by
    apply R.mem_cartanSubgroup.mpr
    intro Z hZ
    apply (R.adjoint_eq_self_iff_commute _ Z).mpr
    change Commute (R.toUnits (R.exp X) : A) (Z : A)
    let := moduleNormedRing A
    let := moduleNormedAlgebra A
    rw [R.coe_toUnits_exp]
    exact (R.commute_of_mem_thetaStableCartan ht.isThetaStableCartan X.property hZ).exp_left
  have hc : R.cartanSubgroup t ≤ Subgroup.centralizer {y} := fun _ hx =>
    Subgroup.mem_centralizer_singleton_iff.mpr (R.commute_of_mem_cartanSubgroup_of_connected ht.1 hx hy).eq
  have hn : IsNormalizingFunction (R.cartanSubgroup t) η 1 :=
    ⟨measurable_one, fun _ => by simp⟩
  have hm : Measurable (fun x : R.zeroGroup => f ((x⁻¹ * y * x : R.zeroGroup) : G)) :=
    (hf.comp ((continuous_inv.mul continuous_const).mul continuous_id)).measurable
  unfold cartanOrbitalIntegral centralizingOrbitFunction
  rw [dite_eq_left hc, hν.integral_descend_eq (R.isClosed_cartanSubgroup t) hn _ hm]
  simp only [Pi.one_apply, ENNReal.toReal_one, one_smul, Subgroup.coe_mul, Subgroup.coe_inv]
  rfl

end Langlands.RealReductive.RealReductiveGroup
