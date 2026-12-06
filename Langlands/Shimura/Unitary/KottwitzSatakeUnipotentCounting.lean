import Langlands.Shimura.Unitary.KottwitzSatakeOrbital
import Langlands.Shimura.Unitary.KottwitzSatakeUnipotentHaar
import Mathlib.MeasureTheory.Measure.Count

/-! # Counting the unipotent cosets of exponent zero -/

noncomputable section

open NumberField MeasureTheory Topology
open scoped Classical TensorProduct ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1000000

universe u v w uS

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.HarmonicAnalysis

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}
variable {S : Type uS} [Field S] [Algebra ℚ S]
variable {C : GeometricChart c θ} {e : S →ₐ[ℚ] PadicAlgCl p}
variable {J : Subgroup (σ.rationalInvolution.Points S)}
variable (I : IwasawaExponents (σ := σ) (c := c) (θ := θ) (S := S) hΦ C e J)

local notation "R" => S ⊗[ℚ] A
local notation "G" => σ.rationalInvolution.Points S
local notation "U" => upperUnipotentGroup C e

/-- The right-level coset represented by an upper unipotent point has exponent zero. -/
def IwasawaExponents.upperUnipotentQuotient (u : U) : I.zeroFibre :=
  ⟨((u : G) : G ⧸ J), (I.exponent_spec _ 0).mpr
    ⟨1, u, ⟨by simp, by simp [cocharExtend]⟩,
      (mem_upperUnipotentGroup_iff C e).mp u.property, by simp⟩⟩

theorem IwasawaExponents.upperUnipotentQuotient_surjective (hn : 0 < n) :
    Function.Surjective I.upperUnipotentQuotient := by
  intro q
  obtain ⟨u, hu, hq⟩ := I.exists_upperUnipotent_of_exponent_zero hn q
  exact ⟨⟨u, (mem_upperUnipotentGroup_iff C e).mpr hu⟩, Subtype.ext hq⟩

/-- The fibre over a coset of a unipotent point is its left translate of the
intersection of the unipotent group with the level. -/
theorem IwasawaExponents.upperUnipotentQuotient_fibre (u : U) :
    I.upperUnipotentQuotient ⁻¹' {I.upperUnipotentQuotient u} =
      (fun v : U => u⁻¹ * v) ⁻¹' (Subtype.val ⁻¹' (J : Set G)) := by
  ext v
  change I.upperUnipotentQuotient v = I.upperUnipotentQuotient u ↔ (u : G)⁻¹ * (v : G) ∈ J
  rw [eq_comm, Subtype.ext_iff]
  exact QuotientGroup.eq

variable [CharZero S] [Module.Finite ℚ A]
variable [ValuativeRel S] [TopologicalSpace S] [IsNonarchimedeanLocalField S]
variable (hn : 0 < n) (f : BaseField p →ₐ[ℚ] S) (he : e.comp f = baseEmbedding p)

private local instance tensorTopology : TopologicalSpace R := moduleTopology S R
private local instance : IsModuleTopology S R := ⟨rfl⟩
private local instance : IsTopologicalRing R := IsModuleTopology.isTopologicalRing S R
private local instance : T2Space R := (AlgebraInvolution.coordinateEquiv S
  (Module.finBasis ℚ A)).toHomeomorph.isEmbedding.t2Space
private local instance : NontriviallyNormedField S := LocalGalois.localNormedField S
private local instance : SecondCountableTopology S := GeneralLocalField.secondCountableTopology S
private local instance (d : Fin n) : SecondCountableTopology (upperSkewDegree C e d) :=
  let b := Module.finBasis S (upperSkewDegree C e d)
  b.equivFun.toContinuousLinearEquiv.toHomeomorph.secondCountableTopology

private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

private local instance : MeasurableSpace I.zeroFibre := ⊤

include hn in
omit [CharZero S] in
private theorem isOpen_upperUnipotentQuotient_fibre (hJ : IsOpen (J : Set G)) (q : I.zeroFibre) :
    IsOpen (I.upperUnipotentQuotient ⁻¹' {q}) := by
  obtain ⟨u, rfl⟩ := I.upperUnipotentQuotient_surjective hn q
  rw [I.upperUnipotentQuotient_fibre]
  exact (hJ.preimage continuous_subtype_val).preimage (continuous_const.mul continuous_id)

include hn f he in
theorem IwasawaExponents.zeroFibre_countable (hJ : IsOpen (J : Set G)) :
    Countable I.zeroFibre := by
  let : SecondCountableTopology U :=
    (upperUnipotentGradedHomeomorph C e hn f he).secondCountableTopology
  have hd : Pairwise (fun a b : I.zeroFibre =>
      Disjoint (I.upperUnipotentQuotient ⁻¹' {a}) (I.upperUnipotentQuotient ⁻¹' {b})) :=
    fun _ _ hab => (Set.disjoint_singleton.mpr hab).preimage _
  exact hd.countable_of_isOpen_disjoint (isOpen_upperUnipotentQuotient_fibre I hn hJ)
    (fun q => (Set.singleton_nonempty q).preimage (I.upperUnipotentQuotient_surjective hn))

include hn f he in
theorem IwasawaExponents.measurable_upperUnipotentQuotient (hJ : IsOpen (J : Set G)) :
    Measurable I.upperUnipotentQuotient := by
  let : Countable I.zeroFibre := I.zeroFibre_countable hn f he hJ
  exact measurable_to_countable' fun q => (isOpen_upperUnipotentQuotient_fibre I hn hJ q).measurableSet

local notation "μ" => upperUnipotentHaar C e hn f he

/-- Pushing unipotent Haar measure to the exponent-zero cosets gives counting
measure scaled by the volume of the intersection with the level. -/
theorem IwasawaExponents.map_upperUnipotentQuotient (hJ : IsOpen (J : Set G)) :
    (μ).map I.upperUnipotentQuotient =
      (μ) (Subtype.val ⁻¹' (J : Set G)) • Measure.count := by
  let : Countable I.zeroFibre := I.zeroFibre_countable hn f he hJ
  let : Measure.IsHaarMeasure (μ) := isHaarMeasure_upperUnipotentHaar C e hn f he
  apply Measure.ext_of_singleton
  intro q
  obtain ⟨u, rfl⟩ := I.upperUnipotentQuotient_surjective hn q
  rw [Measure.map_apply (I.measurable_upperUnipotentQuotient hn f he hJ) (MeasurableSet.singleton _),
    I.upperUnipotentQuotient_fibre, measure_preimage_mul, Measure.smul_apply,
    Measure.count_singleton, smul_eq_mul, mul_one]

/-- The intersection of the unipotent group with a compact open level has
positive finite Haar measure. -/
theorem upperUnipotentLevel_measure_pos_lt_top
    (hJ : IsOpen (J : Set G)) (hJc : IsCompact (J : Set G)) :
    0 < (μ) (Subtype.val ⁻¹' (J : Set G)) ∧ (μ) (Subtype.val ⁻¹' (J : Set G)) < ∞ := by
  let : Measure.IsHaarMeasure (μ) := isHaarMeasure_upperUnipotentHaar C e hn f he
  have hc := (isClosed_upperUnipotentGroup C e f he).isClosedEmbedding_subtypeVal
  exact ⟨(hJ.preimage continuous_subtype_val).measure_pos _ ⟨1, J.one_mem⟩,
    (hc.isCompact_preimage hJc).measure_lt_top⟩

end Langlands.Shimura.KottwitzLocal
