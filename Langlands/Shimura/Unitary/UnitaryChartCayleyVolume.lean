import Langlands.Shimura.Unitary.UnitaryChartCayleyCoordinates
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.NumberTheory.Padics.RingHoms

/-! # Haar volumes of small Cayley boxes in the unitary centralizer -/

noncomputable section

open NumberField MeasureTheory MeasureTheory.Measure TopologicalSpace Topology
open scoped TensorProduct ENNReal Valued CategoryTheory.MonObj

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Shimura.UnitaryFundamentalLemma

open Langlands.BaseChange Langlands.HarmonicAnalysis KottwitzLocal KottwitzUnramified TraceFormula

variable {p : ℕ} [Fact p.Prime]

set_option hygiene false in
local notation "F₀" => BaseField p
set_option hygiene false in
local notation "O" => IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers
  ℚ (rationalPrimePlace p)

private local instance : NontriviallyNormedField F₀ :=
  Valued.toNontriviallyNormedField F₀ (WithZero (Multiplicative ℤ))

attribute [local instance] baseField_properSpace

private def coordinateBall (d m : ℕ) : OpenAddSubgroup (Fin d → F₀) :=
  IsUltrametricDist.closedBall_openAddSubgroup (Fin d → F₀)
    (pow_pos (baseField_norm_natCast_pos p) m)

private abbrev coordinateLattice (d m : ℕ) : AddSubgroup (Fin d → F₀) :=
  (coordinateBall d m).toAddSubgroup

private theorem mem_coordinateLattice {d m : ℕ} {a : Fin d → F₀} :
    a ∈ coordinateLattice (p := p) d m ↔ ‖a‖ ≤ ‖(p : F₀)‖ ^ m :=
  mem_closedBall_zero_iff

private theorem coordinateLattice_anti (d : ℕ) :
    Antitone (coordinateLattice (p := p) d) := fun _ _ h _ ha =>
  mem_coordinateLattice.mpr ((mem_coordinateLattice.mp ha).trans
    (pow_le_pow_of_le_one (baseField_norm_natCast_pos p).le
      (baseField_norm_natCast_lt_one p).le h))

private def scaledIntegralCoordinates (d m : ℕ) :
    (Fin d → O) ≃+ coordinateLattice (p := p) d m := by
  let f : (Fin d → O) →+ coordinateLattice (p := p) d m :=
    { toFun := fun a => ⟨_, mem_coordinateLattice.mpr ((exists_eq_pow_mul_iff m _).mp ⟨a, rfl⟩)⟩
      map_zero' := by ext i; simp
      map_add' := by intro a b; ext i; simp [mul_add] }
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    funext i
    apply Subtype.ext
    exact mul_left_cancel₀ (pow_ne_zero m (baseField_natCast_ne_zero p))
      (congrArg (fun c : coordinateLattice (p := p) d m => c.val i) hab)
  · intro a
    obtain ⟨b, hb⟩ := (exists_eq_pow_mul_iff m a.val).mpr (mem_coordinateLattice.mp a.property)
    exact ⟨b, Subtype.ext hb.symm⟩

private theorem card_coordinateLattice_quotient (d m k : ℕ) :
    Nat.card (coordinateLattice (p := p) d m ⧸
      (coordinateLattice (p := p) d (m + k)).addSubgroupOf (coordinateLattice (p := p) d m)) =
      p ^ (k * d) := by
  let e := scaledIntegralCoordinates (p := p) d m
  let integralEquiv : O ≃ₐ[ℤ] ℤ_[p] :=
    (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) ⟨p, Fact.out⟩).symm.toAlgEquiv
  let reduction : O →+* ZMod (p ^ k) := (PadicInt.toZModPow k).comp integralEquiv.toRingHom
  have hred (a : O) : reduction a = 0 ↔ ∃ b : O, a = (p : O) ^ k * b := by
    change (PadicInt.toZModPow k : ℤ_[p] →+* ZMod (p ^ k)) (integralEquiv a) = 0 ↔ _
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨integralEquiv.symm b, integralEquiv.injective ?_⟩
      simpa only [map_mul, map_pow, map_natCast, AlgEquiv.apply_symm_apply] using hb
    · rintro ⟨b, rfl⟩
      exact ⟨integralEquiv b, by simp only [map_mul, map_pow, map_natCast]⟩
  let f : coordinateLattice (p := p) d m →+ (Fin d → ZMod (p ^ k)) :=
    { toFun := fun a i => reduction (e.symm a i)
      map_zero' := by funext i; simp
      map_add' := by intro a b; funext i; simp }
  have hf : Function.Surjective f := by
    intro a
    have hs : Function.Surjective reduction :=
      (ZMod.ringHom_surjective (PadicInt.toZModPow k)).comp integralEquiv.surjective
    choose b hb using fun i => hs (a i)
    refine ⟨e b, funext fun i => ?_⟩
    change reduction (e.symm (e b) i) = a i
    simpa only [e.symm_apply_apply] using hb i
  have hk : f.ker = (coordinateLattice (p := p) d (m + k)).addSubgroupOf
      (coordinateLattice (p := p) d m) := by
    ext a
    obtain ⟨b, rfl⟩ := e.surjective a
    rw [AddMonoidHom.mem_ker]
    change (fun i => reduction (e.symm (e b) i)) = 0 ↔
      (e b).val ∈ coordinateLattice (p := p) d (m + k)
    rw [e.symm_apply_apply, mem_coordinateLattice, ← exists_eq_pow_mul_iff]
    change (fun i => reduction (b i)) = 0 ↔
      ∃ c : Fin d → O, (fun i => (p : F₀) ^ m * (b i : F₀)) =
        fun i => (p : F₀) ^ (m + k) * (c i : F₀)
    constructor
    · intro hb
      choose c hc using fun i => (hred (b i)).mp (congrFun hb i)
      exact ⟨c, funext fun i => by simp [hc i, pow_add, mul_assoc]⟩
    · rintro ⟨c, hc⟩
      funext i
      apply (hred (b i)).mpr
      refine ⟨c i, Subtype.ext ?_⟩
      apply mul_left_cancel₀ (pow_ne_zero m (baseField_natCast_ne_zero p))
      simpa [pow_add, mul_assoc] using congrFun hc i
  rw [← hk, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf).toEquiv,
    Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_fin, ZMod.card, ← pow_mul]

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
  {u : UnitaryPoints p D} {d : ℕ}

set_option hygiene false in
local notation "B" => (F₀ ⊗[ℚ] A)
local notation "box" => cayleyBox (UnitaryCentralizer u) (unitaryUnit p D)

private theorem unitaryCayleyBox_eq_chartImage (b : Fin d → B) (m : ℕ) :
    box b m = chartImage (unitaryCayleyRelation (u := u) b) (coordinateLattice (p := p) d m) := by
  ext x
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨_, mem_coordinateLattice.mpr ((exists_eq_pow_mul_iff m _).mp ⟨a, rfl⟩), ha⟩
  · rintro ⟨a, ha, hx⟩
    obtain ⟨z, rfl⟩ := (exists_eq_pow_mul_iff m a).mpr (mem_coordinateLattice.mp ha)
    exact ⟨z, hx⟩

variable (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
  (hreg : ∀ w, ((chartUnit c u).val w).charpoly.Separable) {b : Fin d → B}
  (hb : IsTangentBasis (IsUnitaryTangent p D (unitaryUnit p D u)) b)

include c hreg hb

/-- Sufficiently small Cayley boxes in a tangent basis are compact identity neighbourhoods. -/
theorem exists_unitaryCayleyBox_compact_nhds :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, IsCompact (box b m) ∧ box b m ∈ 𝓝 (1 : UnitaryCentralizer u) := by
  obtain ⟨r, hr, _, hcompact, hnhds⟩ := exists_unitaryCayleyChart c hreg hb
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one hr (baseField_norm_natCast_lt_one p)
  refine ⟨m₀, fun m hm => ?_⟩
  have hrad := (pow_le_pow_of_le_one (baseField_norm_natCast_pos p).le
    (baseField_norm_natCast_lt_one p).le hm).trans hm₀.le
  rw [unitaryCayleyBox_eq_chartImage]
  exact ⟨hcompact _ (isCompact_closedBall _ _) (Metric.closedBall_subset_closedBall hrad),
    hnhds _ (pow_pos (baseField_norm_natCast_pos p) _) hrad⟩

/-- A positive prescribed scale is attained by a Haar measure on all sufficiently small
Cayley boxes in the reference basis. -/
theorem exists_unitaryHaar_with_cayleyBox_measure (s : NNReal) (hs : 0 < s) :
    ∃ mu : Measure (UnitaryCentralizer u), mu.IsHaarMeasure ∧
      ∃ m₀ : ℕ, ∀ m ≥ m₀, mu (box b m) = (s : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ (m * d) := by
  let : T2Space (UnitaryCentralizer u) := unitaryCentralizer_t2Space u
  let : LocallyCompactSpace (UnitaryCentralizer u) := unitaryCentralizer_locallyCompactSpace u
  obtain ⟨r, hr, hR, hcompact, hnhds⟩ := exists_unitaryCayleyChart c hreg hb
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one hr (baseField_norm_natCast_lt_one p)
  have hrad {m : ℕ} (hm : m₀ ≤ m) : ‖(p : F₀)‖ ^ m ≤ r :=
    (pow_le_pow_of_le_one (baseField_norm_natCast_pos p).le
      (baseField_norm_natCast_lt_one p).le hm).trans hm₀.le
  have hboxCompact {m : ℕ} (hm : m₀ ≤ m) : IsCompact (box b m) := by
    rw [unitaryCayleyBox_eq_chartImage]
    exact hcompact _ (isCompact_closedBall _ _) (Metric.closedBall_subset_closedBall (hrad hm))
  have hn : box b m₀ ∈ 𝓝 (1 : UnitaryCentralizer u) := by
    rw [unitaryCayleyBox_eq_chartImage]
    exact hnhds _ (pow_pos (baseField_norm_natCast_pos p) _) (hrad le_rfl)
  let C : PositiveCompacts (UnitaryCentralizer u) :=
    ⟨⟨box b m₀, hboxCompact le_rfl⟩, ⟨1, mem_interior_iff_mem_nhds.mpr hn⟩⟩
  let N := (p : ℝ≥0∞)
  have hN0 : N ≠ 0 := by
    change (p : ℝ≥0∞) ≠ 0
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hNt : N ≠ ⊤ := ENNReal.natCast_ne_top p
  let t := (s : ℝ≥0∞) * N⁻¹ ^ (m₀ * d)
  let mu := t • haarMeasure C
  have hmu : mu.IsHaarMeasure := IsHaarMeasure.smul (haarMeasure C)
    (mul_ne_zero (by exact_mod_cast hs.ne') (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr hNt)))
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hN0)))
  have hmu₀ : mu (box b m₀) = t := by
    change (t • haarMeasure C) C = t
    rw [Measure.smul_apply, smul_eq_mul, haarMeasure_self, mul_one]
  refine ⟨mu, hmu, m₀, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  let X := coordinateLattice (p := p) d m₀
  let Y := coordinateLattice (p := p) d (m₀ + k)
  let : Finite (X ⧸ Y.addSubgroupOf X) := Nat.finite_of_card_ne_zero (by
    rw [show Nat.card (X ⧸ Y.addSubgroupOf X) = p ^ (k * d) from
      card_coordinateLattice_quotient d m₀ k]
    exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hmeas : MeasurableSet (chartImage (unitaryCayleyRelation (u := u) b) (Y : Set _)) :=
    unitaryCayleyBox_eq_chartImage (u := u) b (m₀ + k) ▸ (hboxCompact hm).isClosed.measurableSet
  have hvol := hR.measure_chartImage mu (X := X) (Y := Y)
    (fun a ha => (mem_coordinateLattice.mp ha).trans hm₀.le)
    (coordinateLattice_anti d hm) (fun _ => mem_coordinateLattice) hmeas
  rw [← unitaryCayleyBox_eq_chartImage (u := u) b m₀,
    ← unitaryCayleyBox_eq_chartImage (u := u) b (m₀ + k),
    card_coordinateLattice_quotient, Nat.cast_pow, hmu₀] at hvol
  change t = N ^ (k * d) * mu (box b (m₀ + k)) at hvol
  have hk0 : N ^ (k * d) ≠ 0 := pow_ne_zero _ hN0
  have hkt : N ^ (k * d) ≠ ⊤ := ENNReal.pow_ne_top hNt
  apply (ENNReal.mul_left_inj hk0 hkt).mp
  calc
    mu (box b (m₀ + k)) * N ^ (k * d) = t := by rw [mul_comm, ← hvol]
    t = _ := by
      change t = (s : ℝ≥0∞) * N⁻¹ ^ ((m₀ + k) * d) * N ^ (k * d)
      rw [Nat.add_mul, pow_add, mul_assoc, mul_assoc,
        ← (ENNReal.inv_pow : (N ^ (k * d))⁻¹ = N⁻¹ ^ (k * d)),
        ENNReal.inv_mul_cancel hk0 hkt, mul_one]

/-- A determinant-one basis change preserves the Haar masses of sufficiently small
unitary Cayley boxes. -/
theorem exists_unitaryCayleyBox_measure_eq_of_det_eq_one
    (P : Matrix (Fin d) (Fin d) F₀) (hP : P.det = 1)
    (mu : Measure (UnitaryCentralizer u)) [mu.IsMulLeftInvariant] :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, mu (box (fun j => ∑ i, P i j • b i) m) = mu (box b m) := by
  classical
  let : T2Space (UnitaryCentralizer u) := unitaryCentralizer_t2Space u
  obtain ⟨r, hr, hR, hcompact, _⟩ := exists_unitaryCayleyChart c hreg hb
  let q := ‖(p : F₀)‖
  have hq0 : 0 < q := baseField_norm_natCast_pos p
  have hq1 : q < 1 := baseField_norm_natCast_lt_one p
  have hPu : IsUnit P.det := hP.symm ▸ isUnit_one
  let T : (Fin d → F₀) ≃ₗ[F₀] (Fin d → F₀) := P.toLinearEquiv' (P.invertibleOfIsUnitDet hPu)
  have hTapp (a : Fin d → F₀) : T a = P.mulVec a := Matrix.toLin'_apply _ _
  have hTdet : LinearEquiv.det T = 1 := by
    refine Units.ext ?_
    rw [LinearEquiv.coe_det, Units.val_one]
    change LinearMap.det (Matrix.toLin' P) = 1
    rw [LinearMap.det_toLin', hP]
  let T₁ := LinearMap.toContinuousLinearMap T.toLinearMap
  let T₂ := LinearMap.toContinuousLinearMap T.symm.toLinearMap
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one
    (div_pos hr (by positivity : 0 < ‖T₁‖ + 1)) hq1
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < 1 / (‖T₂‖ + 1)) hq1
  refine ⟨m₀, fun m hm => ?_⟩
  have hrad : (‖T₁‖ + 1) * q ^ m ≤ r := by
    have hqm := (pow_le_pow_of_le_one hq0.le hq1.le hm).trans_lt hm₀
    have h := (lt_div_iff₀ (by positivity : 0 < ‖T₁‖ + 1)).mp hqm
    linarith
  have hkb : ‖T₂‖ * q ^ k ≤ 1 := by
    have h := (lt_div_iff₀ (by positivity : 0 < ‖T₂‖ + 1)).mp hk
    have := pow_nonneg hq0.le k
    nlinarith
  let X₁ := coordinateLattice (p := p) d m
  let Y := coordinateLattice (p := p) d (m + k)
  let X₂ := X₁.map T.toLinearMap.toAddMonoidHom
  have hX₂set : (X₂ : Set (Fin d → F₀)) = T '' X₁ := AddSubgroup.coe_map _ _
  have hX₁r : ∀ a ∈ X₁, ‖a‖ ≤ r := fun a ha => by
    have ha' := mem_coordinateLattice.mp ha
    calc ‖a‖ ≤ q ^ m := ha'
      _ ≤ (‖T₁‖ + 1) * q ^ m := by nlinarith [norm_nonneg T₁, pow_nonneg hq0.le m]
      _ ≤ r := hrad
  have hX₂r : ∀ a ∈ X₂, ‖a‖ ≤ r := by
    rintro _ ⟨a, ha, rfl⟩
    have ha' := mem_coordinateLattice.mp ha
    calc ‖T a‖ ≤ ‖T₁‖ * ‖a‖ := T₁.le_opNorm a
      _ ≤ ‖T₁‖ * q ^ m := by gcongr
      _ ≤ (‖T₁‖ + 1) * q ^ m := by nlinarith [pow_nonneg hq0.le m]
      _ ≤ r := hrad
  have hYX₁ : Y ≤ X₁ := coordinateLattice_anti d (Nat.le_add_right m k)
  have hYX₂ : Y ≤ X₂ := fun a ha => by
    refine ⟨T.symm a, mem_coordinateLattice.mpr ?_, T.apply_symm_apply a⟩
    have ha' := mem_coordinateLattice.mp ha
    calc ‖T.symm a‖ ≤ ‖T₂‖ * ‖a‖ := T₂.le_opNorm a
      _ ≤ ‖T₂‖ * q ^ (m + k) := by gcongr
      _ = (‖T₂‖ * q ^ k) * q ^ m := by ring
      _ ≤ 1 * q ^ m := by gcongr
      _ = q ^ m := one_mul _
  have hX₁c : IsCompact (X₁ : Set (Fin d → F₀)) := isCompact_closedBall 0 _
  have hX₂c : IsCompact (X₂ : Set (Fin d → F₀)) := hX₂set ▸ hX₁c.image T₁.continuous
  have hYc : IsCompact (Y : Set (Fin d → F₀)) := isCompact_closedBall 0 _
  have hYo : IsOpen (Y : Set (Fin d → F₀)) := (coordinateBall d (m + k)).isOpen
  let := finite_quotient_of_isCompact_of_isOpen hX₁c hYo
  let := finite_quotient_of_isCompact_of_isOpen hX₂c hYo
  have hYmem (a : Fin d → F₀) : a ∈ Y ↔ ‖a‖ ≤ q ^ (m + k) := mem_coordinateLattice
  have hmeas : MeasurableSet (chartImage (unitaryCayleyRelation b) (Y : Set _)) :=
    (hcompact _ hYc fun a ha => mem_closedBall_zero_iff.mpr (hX₁r a (hYX₁ ha))).isClosed.measurableSet
  have hbox₂ : box (fun j => ∑ i, P i j • b i) m =
      chartImage (unitaryCayleyRelation b) (X₂ : Set _) := by
    rw [unitaryCayleyBox_eq_chartImage, hX₂set, ← chartImage_comp]
    congr 1
    funext a g
    simp only [unitaryCayleyRelation, hTapp, sum_smul_sum_smul]
  rw [hbox₂, unitaryCayleyBox_eq_chartImage,
    hR.measure_chartImage mu hX₂r hYX₂ hYmem hmeas,
    hR.measure_chartImage mu hX₁r hYX₁ hYmem hmeas,
    card_quotient_eq_of_det_eq_one T hTdet hX₁c hX₂set hYo hYc hYX₁ hYX₂]

end Langlands.Shimura.UnitaryFundamentalLemma
