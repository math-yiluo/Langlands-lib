import Langlands.Covering.KazhdanPatterson.KPCentralDiscriminant
import Langlands.Covering.KazhdanPatterson.KPSliceOrbitalMatch

/-! # Normalized orbital matching in multiplicative coordinates -/

noncomputable section
namespace Langlands.KazhdanPatterson

open MeasureTheory QuotientIntegration Filter _root_.Topology HarmonicAnalysis UnitConjugation
open LinearHaarScaling.Internal (absE)

variable {F A B C : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  [Ring A] [Algebra F A] [FiniteDimensional F A] [TopologicalSpace A]
  [IsTopologicalRing A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]
  [Ring B] [Algebra F B] [FiniteDimensional F B] [TopologicalSpace B]
  [IsTopologicalRing B] [MeasurableSpace Bˣ] [BorelSpace Bˣ]
  [Ring C] [Algebra F C] [FiniteDimensional F C] [TopologicalSpace C]
  [IsTopologicalRing C] [MeasurableSpace Cˣ] [BorelSpace Cˣ]

theorem KPOrbitalMatchVia.trans {i : B →ₐ[F] A} {j : C →ₐ[F] B}
    {μA : Measure Aˣ} {μB : Measure Bˣ} {μC : Measure Cˣ}
    {g : SchwartzBruhat A} {f : SchwartzBruhat B} {b : SchwartzBruhat C}
    {x : B} {y : A} {z : C} (h : KPOrbitalMatchVia i μA μB g f x y)
    (h' : KPOrbitalMatchVia j μB μC f b z x) : KPOrbitalMatchVia (i.comp j) μA μC g b z y := by
  obtain ⟨E, he, hE⟩ := h
  obtain ⟨D, hd, hD⟩ := h'
  refine ⟨D.trans E, fun γ => ?_, hE.trans hD⟩
  change (E (D γ)).val = _
  rw [he, hd]
  rfl

/-- Affine chart at a unit, sending zero to that unit. -/
def kpUnitChart (s : Aˣ) : A ≃ₜ A where
  toFun x := s.val * (1 + x)
  invFun x := (↑s⁻¹ : A) * x - 1
  left_inv x := by dsimp only; rw [Units.inv_mul_cancel_left, add_comm, add_sub_cancel_right]
  right_inv x := by dsimp only; rw [add_comm, sub_add_cancel, Units.mul_inv_cancel_left]
  continuous_toFun := continuous_const.mul (continuous_const.add continuous_id)
  continuous_invFun := (continuous_const.mul continuous_id).sub continuous_const

variable [CharZero F] [IsSemisimpleRing A] [IsModuleTopology F A]

private theorem chart_match (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Algebra F A] [FiniteDimensional F A]
    [IsModuleTopology F A] (s : Aˣ) (hz : ∀ x : A, Commute (s : A) x)
    (μ : Measure Aˣ) (g : SchwartzBruhat A) (x : A) (hx : x ∈ regularSet F A) (c : ℝ)
    (hc : kpLieDelta F (kpUnitChart s x) = kpLieDelta F x * c) :
    KPOrbitalMatchVia (AlgHom.id F A) μ μ g
      ((c : ℂ) • schwartzBruhatCompHomeomorph (kpUnitChart s) g) x (kpUnitChart s x) := by
  let y := kpUnitChart s x
  let f := schwartzBruhatCompHomeomorph (kpUnitChart s) g
  let Θ := ContinuousMulEquiv.refl Aˣ
  have hH (γ : Aˣ) : Θ γ ∈ conjugationCentralizer x ↔ γ ∈ conjugationCentralizer y := by
    rw [mem_conjugationCentralizer_iff, mem_conjugationCentralizer_iff]
    change (γ : A) * x = x * γ.val ↔ γ.val * (s.val * (1 + x)) = s.val * (1 + x) * γ.val
    rw [← mul_assoc, ← (hz γ.val).eq, mul_assoc, mul_assoc, s.mul_right_inj,
      mul_add, add_mul, mul_one, one_mul, add_right_inj]
  let H := conjugationCentralizer y
  let J := conjugationCentralizer x
  let E := subgroupEquiv Θ hH
  refine ⟨E.symm, fun _ => rfl, ?_⟩
  change KPOrbitalMatchAt F μ μ g ((c : ℂ) • f) x y E.symm
  intro _ _ μH _ _ ν hν hconv
  let : MeasurableSpace (LeftQuotient J) := borel _
  let : BorelSpace (LeftQuotient J) := ⟨rfl⟩
  let ν' := ν.map (cosetHomeomorph Θ hH)
  let μJ := μH.map E
  have : μJ.IsHaarMeasure := E.isHaarMeasure_map μH
  have : μJ.IsMulRightInvariant := isMulRightInvariant_map E μH
  have hpres : MeasurePreserving E.symm μJ μH := by
    have he : Measurable (E : H → J) := E.continuous.measurable
    have he' : Measurable (E.symm : J → H) := E.symm.continuous.measurable
    refine ⟨he', ?_⟩
    change (μH.map E).map E.symm = μH
    rw [Measure.map_map he' he, show (E.symm : J → H) ∘ E = id from funext E.symm_apply_apply,
      Measure.map_id]
  have hcompat : IsCompatible J μ μJ ν' := by
    have hm : μ.map Θ = μ := Measure.map_id
    rw [← hm]
    exact isCompatible_map_cosetHomeomorph Θ hH μ μH ν hν
  have : ν'.Regular := hcompat.regular
  let : T2Space F := LocalFieldTopology.t2Space F
  have hconv' : OrbitalIntegralConverges x ν' := regularOrbitalConvergence (F := F) x hx ν'
  refine ⟨borel _, ⟨rfl⟩, μJ, inferInstance, inferInstance, ν', hconv', hpres, hcompat, ?_⟩
  have heq : orbitalDistribution x ν' hconv' f = orbitalDistribution y ν hconv g := by
    apply integral_orbitalIntegrand_map_cosetHomeomorph Θ hH g f _ ν
    intro γ
    change g (↑γ⁻¹ * (s.val * (1 + x)) * γ.val) = g (s.val * (1 + ↑γ⁻¹ * x * γ.val))
    rw [← mul_assoc, ← (hz (↑γ⁻¹ : A)).eq, mul_assoc s.val, mul_assoc s.val,
      mul_add (↑γ⁻¹ : A), mul_one, add_mul, Units.inv_mul]
  rw [map_smul, heq, show kpLieDelta F y = _ from hc, mul_smul]
  simp only [Complex.real_smul, smul_eq_mul]

/-- Pullback by the chart, with a fixed positive normalization, gives matches
at every regular point in the algebra. -/
theorem kpCentralChartMatch (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Algebra F A] [FiniteDimensional F A]
    [IsModuleTopology F A] (s : Aˣ) (hz : ∀ x : A, Commute (s : A) x)
    (hs : (_root_.Algebra.lmul F A (s : A)).IsSemisimple) (μ : Measure Aˣ) :
    let P := fun g f => ∀ x : A, (kpUnitChart s x ∈ regularSet F A ↔ x ∈ regularSet F A) ∧
      (x ∈ regularSet F A → KPOrbitalMatchVia (AlgHom.id F A) μ μ g f x (kpUnitChart s x))
    (∀ g, ∃ f, P g f) ∧ (∀ f, ∃ g, P g f) := by
  intro P
  obtain ⟨a, ha, he⟩ := kpCentralDiscriminant F s hz hs
  let c := Real.sqrt (absE a).toReal
  have hc : (c : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    unfold c
    rw [absE_toReal_eq_residueNormalizedAbsoluteValue]
    exact (Real.sqrt_pos.mpr ((LocalField.residueNormalizedAbsoluteValue F).pos ha)).ne'
  have ht (g : SchwartzBruhat A) : P g ((c : ℂ) • schwartzBruhatCompHomeomorph (kpUnitChart s) g) := by
    intro x
    have he' : adjointEta F (kpUnitChart s x) = a * adjointEta F x := he x
    constructor
    · change adjointEta F (kpUnitChart s x) ≠ 0 ↔ adjointEta F x ≠ 0
      rw [he', mul_ne_zero_iff, and_iff_right ha]
    intro hx
    apply chart_match F s hz μ g x hx c
    unfold kpLieDelta c
    rw [he', mul_comm a, show ∀ a b : F, absE (a * b) = absE a * absE b from by intros; simp [absE],
      ENNReal.toReal_mul, Real.sqrt_mul (by positivity)]
  refine ⟨fun g => ⟨_, ht g⟩, fun f => ?_⟩
  let g := schwartzBruhatCompHomeomorph (kpUnitChart s).symm ((c : ℂ)⁻¹ • f)
  have hg : schwartzBruhatCompHomeomorph (kpUnitChart s) g = (c : ℂ)⁻¹ • f := by
    ext x
    simp only [g, schwartzBruhatCompHomeomorph_apply, Homeomorph.symm_apply_apply]
  exact ⟨g, by simpa only [hg, smul_inv_smul₀ hc] using ht g⟩

local notation "C(" F "," S ")" => Subalgebra.centralizer F {S}

/-- The semisimple slice in the coordinates `s * (1 + x)`, centered at zero
in the centralizer. -/
theorem kpUnitSliceMatch [Nontrivial A] (s : Aˣ)
    [IsTopologicalRing (C(F, s.val))] [MeasurableSpace (C(F, s.val))ˣ]
    [BorelSpace (C(F, s.val))ˣ] (hs : (_root_.Algebra.lmul F A s.val).IsSemisimple)
    (μA : Measure Aˣ) [μA.IsHaarMeasure] (μB : Measure (C(F, s.val))ˣ) [μB.IsHaarMeasure] :
    let P := fun g f => ∀ᶠ x : C(F, s.val) in 𝓝 0,
      (kpUnitChart s x.val ∈ regularSet F A ↔ x ∈ regularSet F (C(F, s.val))) ∧
      (kpUnitChart s x.val ∈ regularSet F A →
        KPOrbitalMatchVia (C(F, s.val)).val μA μB g f x (kpUnitChart s x.val))
    (∀ g, ∃ f, P g f) ∧ (∀ f, ∃ g, P g f) := by
  intro P
  let B := C(F, s.val)
  let t : Bˣ :=
    { val := ⟨s.val, by simp [B, Subalgebra.mem_centralizer_iff]⟩
      inv := ⟨↑s⁻¹, by simp [B, Subalgebra.mem_centralizer_iff]⟩
      val_inv := Subtype.ext (Units.mul_inv s)
      inv_val := Subtype.ext (Units.inv_mul s) }
  have hz (x : B) : Commute t.val x :=
    Subtype.ext ((Subalgebra.mem_centralizer_iff F).mp x.property s.val (Set.mem_singleton _))
  have hB : B.toSubmodule ∈ (_root_.Algebra.lmul F A s.val).invtSubmodule :=
    fun _ hx => B.mul_mem t.val.property hx
  have ht : (_root_.Algebra.lmul F B t.val).IsSemisimple := hs.restrict hB
  let : T2Space F := LocalFieldTopology.t2Space F
  let : IsModuleTopology F B := UnitConjugation.isModuleTopology_submodule B.toSubmodule
  let : IsSemisimpleRing B := isSemisimpleRing_centralizer_of_isSemisimple hs
  have hlim : Tendsto (kpUnitChart t) (𝓝 0) (𝓝 t.val) := by
    simpa only [show kpUnitChart t 0 = t.val from by change t.val * (1 + 0) = _; simp] using
      (kpUnitChart t).continuous.tendsto 0
  let Q := fun g b => ∀ᶠ x : B in 𝓝 t.val,
    (x.val ∈ regularSet F A ↔ x ∈ regularSet F B) ∧
    (x.val ∈ regularSet F A → KPOrbitalMatchVia B.val μA μB g b x x.val)
  let R := fun b f => ∀ x : B, (kpUnitChart t x ∈ regularSet F B ↔ x ∈ regularSet F B) ∧
    (x ∈ regularSet F B → KPOrbitalMatchVia (AlgHom.id F B) μB μB b f x (kpUnitChart t x))
  have hcomp (g b f) (hq : Q g b) (hr : R b f) : P g f := by
    filter_upwards [hlim.eventually hq] with x hx
    exact ⟨hx.1.trans (hr x).1, fun hX => (hx.2 hX).trans
      ((hr x).2 ((hr x).1.mp (hx.1.mp hX)))⟩
  obtain ⟨ha, hb⟩ := kpSliceOrbitalMatch hs μA μB
  obtain ⟨hc, hd⟩ := kpCentralChartMatch F t hz ht μB
  constructor
  · intro g
    obtain ⟨b, hq⟩ := ha g
    obtain ⟨f, hr⟩ := hc b
    exact ⟨f, hcomp g b f hq hr⟩
  · intro f
    obtain ⟨b, hr⟩ := hd f
    obtain ⟨g, hq⟩ := hb b
    exact ⟨g, hcomp g b f hq hr⟩

end Langlands.KazhdanPatterson
