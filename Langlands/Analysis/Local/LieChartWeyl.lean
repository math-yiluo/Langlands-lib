import Langlands.Analysis.Local.LieChartLocal
import Langlands.Analysis.CountableBranchPushforward

/-! # Weyl's integration formula for the Lie orbit map of one centralizer -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Langlands.Analysis.WeylChart

open Metric Set Topology MeasureTheory Measure Langlands.QuotientIntegration
open scoped NNReal ENNReal

universe u v

variable {F : Type u} [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F]
  [ProperSpace F]
  {R : Type v} [NormedRing R] [NormedAlgebra F R] [FiniteDimensional F R] [CompleteSpace R]
  [IsUltrametricDist R] [MeasurableSpace R] [BorelSpace R]
  [MeasurableSpace Rˣ] [BorelSpace Rˣ]

section Conjugation

theorem unitConj_mul_apply (a b : Rˣ) (x : R) :
    unitConj (a * b) x = unitConj b (unitConj a x) := by
  simp [mul_assoc]

theorem unitConj_map_mul (g : Rˣ) (a b : R) :
    unitConj g (a * b) = unitConj g a * unitConj g b := by
  simp [mul_assoc]

theorem unitConj_inv_apply_unitConj (g : Rˣ) (x : R) : unitConj g⁻¹ (unitConj g x) = x := by
  simp [mul_assoc]

theorem unitConj_apply_unitConj_inv (g : Rˣ) (x : R) : unitConj g (unitConj g⁻¹ x) = x := by
  simp [mul_assoc]

theorem unitConj_commute (g : Rˣ) {a b : R} (h : a * b = b * a) :
    unitConj g a * unitConj g b = unitConj g b * unitConj g a := by
  rw [← unitConj_map_mul, h, unitConj_map_mul]

theorem unitConj_eq_self_of_commute {g : Rˣ} {z : R} (h : (g : R) * z = z * g) :
    unitConj g z = z := by
  rw [unitConj_apply, mul_assoc, ← h, ← mul_assoc, Units.inv_mul, one_mul]

end Conjugation

section Regular

variable {γ : Rˣ} (hγ : IsRegularPosition F γ) (hcomm : ∀ a b : centralizerAlg F γ, a * b = b * a)

include hγ hcomm in
/-- An element commuting with a transversally regular point of the centralizer lies in the
centralizer. -/
theorem mem_centralizerAlg_of_commute {y : R} (hy : y ∈ centralizerAlg F γ)
    (hreg : IsTransverselyRegular (F := F) hy) {x : R} (hx : x * y = y * x) :
    x ∈ centralizerAlg F γ := by
  have hx' : x ∈ LinearMap.range (defect F γ) ⊔ (centralizerAlg F γ).toSubmodule := by
    rw [hγ.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨v, hv, c, hc, rfl⟩ := Submodule.mem_sup.1 hx'
  have hc' : c ∈ centralizerAlg F γ := (Subalgebra.mem_toSubmodule _).1 hc
  have hcy : c * y = y * c := congrArg Subtype.val (hcomm ⟨c, hc'⟩ ⟨y, hy⟩)
  have h0 : transverseAd (F := F) hy ⟨v, hv⟩ = 0 := by
    apply Subtype.ext
    rw [transverseAd_apply, ZeroMemClass.coe_zero]
    calc v * y - y * v = (v + c) * y - y * (v + c) - (c * y - y * c) := by noncomm_ring
      _ = 0 := by rw [hx, hcy, sub_self, sub_self, sub_zero]
  have hv0 : (⟨v, hv⟩ : LinearMap.range (defect F γ)) = 0 :=
    hreg.1 (h0.trans (map_zero _).symm)
  have hv0' : v = 0 := congrArg Subtype.val hv0
  rw [hv0', zero_add]
  exact hc'

include hγ in
/-- A point of the centralizer whose commutant is contained in the centralizer is transversally
regular. -/
theorem isTransverselyRegular_of_forall_commute {y : R} (hy : y ∈ centralizerAlg F γ)
    (h : ∀ x : R, x * y = y * x → x ∈ centralizerAlg F γ) :
    IsTransverselyRegular (F := F) hy := by
  have hinj : Function.Injective (transverseAd (F := F) hy) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv' : (v : R) * y - y * v = 0 := by
      simpa [transverseAd_apply] using congrArg Subtype.val hv
    have hvC : (v : R) ∈ (centralizerAlg F γ).toSubmodule :=
      (Subalgebra.mem_toSubmodule _).2 (h _ (sub_eq_zero.1 hv'))
    exact Subtype.ext (Submodule.disjoint_def.1 hγ.disjoint _ v.property hvC)
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

end Regular

section Normalizer

variable (F) in
/-- The normalizer of the centralizer subalgebra of `γ` in the group of units. -/
def cartanNormalizer (γ : Rˣ) : Subgroup Rˣ where
  carrier := {n | ∀ y ∈ centralizerAlg F γ, unitConj n y ∈ centralizerAlg F γ ∧
    unitConj n⁻¹ y ∈ centralizerAlg F γ}
  one_mem' := fun y hy => by
    refine ⟨?_, ?_⟩ <;> simpa using hy
  mul_mem' := by
    intro a b ha hb y hy
    refine ⟨?_, ?_⟩
    · rw [unitConj_mul_apply]
      exact (hb _ (ha y hy).1).1
    · rw [mul_inv_rev, unitConj_mul_apply]
      exact (ha _ (hb y hy).2).2
  inv_mem' := by
    intro n hn y hy
    refine ⟨(hn y hy).2, ?_⟩
    rw [inv_inv]
    exact (hn y hy).1

theorem mem_cartanNormalizer {γ n : Rˣ} :
    n ∈ cartanNormalizer F γ ↔ ∀ y ∈ centralizerAlg F γ, unitConj n y ∈ centralizerAlg F γ ∧
      unitConj n⁻¹ y ∈ centralizerAlg F γ :=
  Iff.rfl

theorem torusGroup_le_cartanNormalizer (γ : Rˣ) : torusGroup γ ≤ cartanNormalizer F γ := by
  intro t ht
  rw [mem_cartanNormalizer]
  intro y hy
  have h1 : (t : R) ∈ centralizerAlg F γ := val_mem_centralizerAlg (⟨t, ht⟩ : torusGroup γ)
  have h2 : ((t⁻¹ : Rˣ) : R) ∈ centralizerAlg F γ :=
    val_mem_centralizerAlg (⟨t⁻¹, inv_mem ht⟩ : torusGroup γ)
  rw [unitConj_apply, unitConj_apply, inv_inv]
  exact ⟨Subalgebra.mul_mem _ (Subalgebra.mul_mem _ h2 hy) h1,
    Subalgebra.mul_mem _ (Subalgebra.mul_mem _ h1 hy) h2⟩

end Normalizer

section RegularSet

variable (F) in
/-- The transversally regular points of the centralizer subalgebra. -/
def transverseRegularSet (γ : Rˣ) : Set (centralizerAlg F γ) :=
  {y | IsTransverselyRegular (F := F) y.property}

variable (F) in
/-- The part of the source of the Lie orbit map over the transversally regular points. -/
def lieRegularSource (γ : Rˣ) : Set (LeftQuotient (torusGroup γ) × centralizerAlg F γ) :=
  Prod.snd ⁻¹' transverseRegularSet F γ

variable {γ : Rˣ} (hγ : IsRegularPosition F γ) (hcomm : ∀ a b : centralizerAlg F γ, a * b = b * a)

include hγ hcomm in
/-- The fibers of the Lie orbit map over its regular part are in bijection with the cosets of
the torus in the normalizer of the centralizer. -/
theorem card_fiber_lieOrbitMap (x₀ : lieRegularSource F γ) :
    Nat.card {x : lieRegularSource F γ // lieOrbitMap hcomm x.val = lieOrbitMap hcomm x₀.val} =
      ((torusGroup γ).subgroupOf (cartanNormalizer F γ)).index := by
  obtain ⟨⟨q₀, y₀⟩, h₀⟩ := x₀
  obtain ⟨g₀, rfl⟩ := Quotient.exists_rep q₀
  have hreg₀ : IsTransverselyRegular (F := F) y₀.property := h₀
  have hval : lieOrbitMap hcomm ((⟦g₀⟧ : LeftQuotient (torusGroup γ)), y₀) =
      unitConj g₀ (y₀ : R) := rfl
  have hmemC (n : cartanNormalizer F γ) :
      unitConj (n : Rˣ) (y₀ : R) ∈ centralizerAlg F γ :=
    ((mem_cartanNormalizer.1 n.property) _ y₀.property).1
  have hregn (n : cartanNormalizer F γ) : IsTransverselyRegular (F := F) (hmemC n) := by
    refine isTransverselyRegular_of_forall_commute hγ (hmemC n) fun x hx => ?_
    have h1 : unitConj (n : Rˣ)⁻¹ x * y₀ = y₀ * unitConj (n : Rˣ)⁻¹ x := by
      have := unitConj_commute ((n : Rˣ)⁻¹) hx
      rwa [unitConj_inv_apply_unitConj] at this
    have h2 := mem_centralizerAlg_of_commute hγ hcomm y₀.property hreg₀ h1
    have h3 := ((mem_cartanNormalizer.1 n.property) _ h2).1
    rwa [unitConj_apply_unitConj_inv] at h3
  let φ : cartanNormalizer F γ → lieRegularSource F γ := fun n =>
    ⟨(leftQuotientMap (torusGroup γ) ((n : Rˣ)⁻¹ * g₀), ⟨unitConj (n : Rˣ) y₀, hmemC n⟩),
      hregn n⟩
  have hφ (n : cartanNormalizer F γ) :
      lieOrbitMap hcomm (φ n).val = lieOrbitMap hcomm ((⟦g₀⟧ : LeftQuotient (torusGroup γ)), y₀) := by
    rw [hval]
    change unitConj ((n : Rˣ)⁻¹ * g₀) (unitConj (n : Rˣ) y₀) = _
    rw [unitConj_mul_apply, unitConj_inv_apply_unitConj]
  let ψ : cartanNormalizer F γ → {x : lieRegularSource F γ //
      lieOrbitMap hcomm x.val = lieOrbitMap hcomm ((⟦g₀⟧ : LeftQuotient (torusGroup γ)), y₀)} :=
    fun n => ⟨φ n, hφ n⟩
  have hψ (a b : cartanNormalizer F γ) (hab : a⁻¹ * b ∈ (torusGroup γ).subgroupOf
      (cartanNormalizer F γ)) : ψ a = ψ b := by
    have hab' : (a : Rˣ)⁻¹ * (b : Rˣ) ∈ torusGroup γ := by
      simpa using Subgroup.mem_subgroupOf.1 hab
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change leftQuotientMap (torusGroup γ) ((a : Rˣ)⁻¹ * g₀) =
        leftQuotientMap (torusGroup γ) ((b : Rˣ)⁻¹ * g₀)
      apply Quotient.sound
      change QuotientGroup.rightRel (torusGroup γ) _ _
      rw [QuotientGroup.rightRel_apply]
      have : ((b : Rˣ)⁻¹ * g₀) * ((a : Rˣ)⁻¹ * g₀)⁻¹ = ((a : Rˣ)⁻¹ * (b : Rˣ))⁻¹ := by group
      rw [this]
      exact inv_mem hab'
    · change unitConj (a : Rˣ) (y₀ : R) = unitConj (b : Rˣ) (y₀ : R)
      have hb : (b : Rˣ) = (a : Rˣ) * ((a : Rˣ)⁻¹ * (b : Rˣ)) := by group
      rw [hb, unitConj_mul_apply]
      have hc : (((a : Rˣ)⁻¹ * (b : Rˣ) : Rˣ) : R) * unitConj (a : Rˣ) (y₀ : R) =
          unitConj (a : Rˣ) (y₀ : R) * (((a : Rˣ)⁻¹ * (b : Rˣ) : Rˣ) : R) :=
        congrArg Subtype.val (hcomm ⟨_, val_mem_centralizerAlg (⟨_, hab'⟩ : torusGroup γ)⟩
          ⟨_, hmemC a⟩)
      exact (unitConj_eq_self_of_commute hc).symm
  let Ψ : cartanNormalizer F γ ⧸ (torusGroup γ).subgroupOf (cartanNormalizer F γ) →
      {x : lieRegularSource F γ //
        lieOrbitMap hcomm x.val = lieOrbitMap hcomm ((⟦g₀⟧ : LeftQuotient (torusGroup γ)), y₀)} :=
    Quotient.lift ψ fun a b hab => hψ a b (QuotientGroup.leftRel_apply.1 hab)
  have hinj : Function.Injective Ψ := by
    intro qa qb h
    induction qa using Quotient.inductionOn with
    | h a =>
    induction qb using Quotient.inductionOn with
    | h b =>
    apply Quotient.sound
    change QuotientGroup.leftRel _ a b
    rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf]
    have h1 : leftQuotientMap (torusGroup γ) ((a : Rˣ)⁻¹ * g₀) =
        leftQuotientMap (torusGroup γ) ((b : Rˣ)⁻¹ * g₀) :=
      congrArg (fun x => x.val.val.1) h
    have h2 := Quotient.exact h1
    change QuotientGroup.rightRel (torusGroup γ) _ _ at h2
    rw [QuotientGroup.rightRel_apply] at h2
    have : ((a⁻¹ * b : cartanNormalizer F γ) : Rˣ) =
        (((b : Rˣ)⁻¹ * g₀) * ((a : Rˣ)⁻¹ * g₀)⁻¹)⁻¹ := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group
    rw [this]
    exact inv_mem h2
  have hsurj : Function.Surjective Ψ := by
    rintro ⟨⟨⟨q, y⟩, hreg⟩, hx⟩
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    have hreg' : IsTransverselyRegular (F := F) y.property := hreg
    have hx' : unitConj g (y : R) = unitConj g₀ (y₀ : R) := hx
    have hy : unitConj (g₀ * g⁻¹) (y₀ : R) = y := by
      rw [unitConj_mul_apply, ← hx', unitConj_inv_apply_unitConj]
    have hy0 : unitConj (g₀ * g⁻¹)⁻¹ (y : R) = y₀ := by
      rw [← hy, unitConj_inv_apply_unitConj]
    have hn : g₀ * g⁻¹ ∈ cartanNormalizer F γ := by
      rw [mem_cartanNormalizer]
      intro c hc
      have hcy : c * y = y * c := congrArg Subtype.val (hcomm ⟨c, hc⟩ y)
      have hcy₀ : c * y₀ = y₀ * c := congrArg Subtype.val (hcomm ⟨c, hc⟩ y₀)
      refine ⟨?_, ?_⟩
      · have h1 := unitConj_commute (g₀ * g⁻¹) hcy₀
        rw [hy] at h1
        exact mem_centralizerAlg_of_commute hγ hcomm y.property hreg' h1
      · have h1 := unitConj_commute (g₀ * g⁻¹)⁻¹ hcy
        rw [hy0] at h1
        exact mem_centralizerAlg_of_commute hγ hcomm y₀.property hreg₀ h1
    refine ⟨Quotient.mk _ ⟨g₀ * g⁻¹, hn⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change leftQuotientMap (torusGroup γ) ((g₀ * g⁻¹)⁻¹ * g₀) =
        leftQuotientMap (torusGroup γ) g
      congr 1
      group
    · change unitConj (g₀ * g⁻¹) (y₀ : R) = y
      exact hy
  rw [Subgroup.index_eq_card]
  exact (Nat.card_congr (Equiv.ofBijective Ψ ⟨hinj, hsurj⟩)).symm

end RegularSet

section Scale

/-- A linear endomorphism of a finite-dimensional normed space that preserves norms fixes every
additive Haar measure. -/
theorem map_addHaar_eq_self_of_norm_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace F E]
    [FiniteDimensional F E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (L : E →ₗ[F] E) (hL : ∀ v, ‖L v‖ = ‖v‖) : μ.map L = μ := by
  have : ProperSpace E := FiniteDimensional.proper F E
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun v hv => by
    rw [← norm_eq_zero, ← hL, hv, norm_zero]
  let Le : E ≃L[F] E :=
    (LinearEquiv.ofBijective L ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩).toContinuousLinearEquiv
  have hLe : (Le : E → E) = L := rfl
  have hLm : Measurable L := (LinearMap.continuous_of_finiteDimensional L).measurable
  have : (μ.map L).IsAddHaarMeasure := by
    rw [← hLe]
    exact Le.isAddHaarMeasure_map μ
  obtain ⟨s, -, -, hs⟩ := exists_eq_smul_addHaar (μ.map L) μ
  have hB : (L : E → E) ⁻¹' closedBall 0 1 = closedBall 0 1 := by
    ext v
    simp [hL]
  have h1 : (μ.map L) (closedBall 0 1) = μ (closedBall 0 1) := by
    rw [Measure.map_apply hLm measurableSet_closedBall, hB]
  rw [hs, Measure.smul_apply, smul_eq_mul] at h1
  have hpos : μ (closedBall 0 1) ≠ 0 := (measure_closedBall_pos μ 0 one_pos).ne'
  have htop : μ (closedBall 0 1) ≠ ⊤ := (isCompact_closedBall 0 1).measure_ne_top
  have hs1 : s = 1 := by
    rw [← ENNReal.mul_left_inj hpos htop, one_mul]
    exact h1
  rw [hs, hs1, one_smul]

variable {γ : Rˣ}

theorem transverseAd_eq_add (y y₀ : centralizerAlg F γ) :
    transverseAd (F := F) y.property =
      transverseAd (F := F) y₀.property + transverseAd (F := F) (y - y₀).property := by
  refine LinearMap.ext fun v => Subtype.ext ?_
  simp only [LinearMap.add_apply, Submodule.coe_add, transverseAd_apply, Subalgebra.coe_sub]
  noncomm_ring

/-- Near a transversally regular point, every point of the centralizer is transversally regular
and its transverse commutator scales additive Haar measure by the same factor. -/
theorem eventually_map_transverseAd (y₀ : centralizerAlg F γ)
    (hreg : IsTransverselyRegular (F := F) y₀.property) :
    ∀ᶠ y in 𝓝 y₀, IsTransverselyRegular (F := F) y.property ∧
      (addHaar : Measure (LinearMap.range (defect F γ))).map (transverseAd (F := F) y.property) =
        addHaar.map (transverseAd (F := F) y₀.property) := by
  let A₀ := transverseAd (F := F) y₀.property
  let E₀ : LinearMap.range (defect F γ) ≃L[F] LinearMap.range (defect F γ) :=
    (LinearEquiv.ofBijective A₀ hreg).toContinuousLinearEquiv
  have hE (w : LinearMap.range (defect F γ)) : A₀ (E₀.symm w) = w := E₀.apply_symm_apply w
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ,
      M = ‖(E₀.symm : LinearMap.range (defect F γ) →L[F] LinearMap.range (defect F γ))‖ :=
    ⟨_, rfl⟩
  have hM : 0 ≤ M := hMdef ▸ ContinuousLinearMap.opNorm_nonneg _
  have hε : (0 : ℝ) < 1 / (M + 1) := by positivity
  filter_upwards [ball_mem_nhds y₀ hε] with y hy
  have hd : ‖((y - y₀ : centralizerAlg F γ) : R)‖ < 1 / (M + 1) := by
    rw [mem_ball, dist_eq_norm] at hy
    exact hy
  set d : centralizerAlg F γ := y - y₀
  let D := transverseAd (F := F) d.property
  let S : LinearMap.range (defect F γ) →ₗ[F] LinearMap.range (defect F γ) :=
    (E₀.symm : LinearMap.range (defect F γ) →L[F] LinearMap.range (defect F γ)).toLinearMap ∘ₗ D
  let T : LinearMap.range (defect F γ) →ₗ[F] LinearMap.range (defect F γ) := LinearMap.id + S
  have hsplit : transverseAd (F := F) y.property = A₀ ∘ₗ T := by
    rw [transverseAd_eq_add y y₀]
    refine LinearMap.ext fun v => ?_
    change A₀ v + D v = A₀ (v + E₀.symm (D v))
    rw [map_add, hE]
  have hD (v : LinearMap.range (defect F γ)) : ‖D v‖ ≤ ‖(d : R)‖ * ‖v‖ := by
    change ‖((D v : LinearMap.range (defect F γ)) : R)‖ ≤ ‖(d : R)‖ * ‖(v : R)‖
    rw [transverseAd_apply, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [mul_comm ‖(d : R)‖]
      exact norm_mul_le _ _
    · rw [norm_neg]
      exact norm_mul_le _ _
  have hMd : M * ‖(d : R)‖ < 1 := by
    calc M * ‖(d : R)‖ ≤ M * (1 / (M + 1)) := mul_le_mul_of_nonneg_left hd.le hM
      _ < 1 := by
        rw [mul_one_div, div_lt_one (by positivity)]
        linarith
  have hiso (v : LinearMap.range (defect F γ)) : ‖T v‖ = ‖v‖ := by
    by_cases hv : v = 0
    · simp [hv]
    have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hSv : ‖S v‖ ≤ M * ‖(d : R)‖ * ‖v‖ := by
      calc ‖S v‖ = ‖E₀.symm (D v)‖ := rfl
        _ ≤ M * ‖D v‖ := hMdef ▸ (E₀.symm : LinearMap.range (defect F γ) →L[F]
            LinearMap.range (defect F γ)).le_opNorm _
        _ ≤ M * (‖(d : R)‖ * ‖v‖) := mul_le_mul_of_nonneg_left (hD v) hM
        _ = M * ‖(d : R)‖ * ‖v‖ := (mul_assoc _ _ _).symm
    have hlt : ‖S v‖ < ‖v‖ :=
      hSv.trans_lt (by simpa using mul_lt_mul_of_pos_right hMd hvpos)
    change ‖v + S v‖ = ‖v‖
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le]
  have hinj : Function.Injective T :=
    (injective_iff_map_eq_zero _).2 fun v hv => by
      rw [← norm_eq_zero, ← hiso v, hv, norm_zero]
  have hbij : Function.Bijective T :=
    ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  have hA₀m : Measurable A₀ := (LinearMap.continuous_of_finiteDimensional A₀).measurable
  have hSm : Measurable T :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  refine ⟨?_, ?_⟩
  · change Function.Bijective (transverseAd (F := F) y.property)
    rw [hsplit, LinearMap.coe_comp]
    exact hreg.comp hbij
  · rw [hsplit, LinearMap.coe_comp, ← Measure.map_map hA₀m hSm,
      map_addHaar_eq_self_of_norm_eq _ _ hiso]

/-- The Haar scaling factor of the transverse commutator, measured on the unit ball. -/
def transverseScale (y : centralizerAlg F γ) : ℝ≥0∞ :=
  (addHaar : Measure (LinearMap.range (defect F γ))).map (transverseAd (F := F) y.property)
      (closedBall 0 1) / (addHaar : Measure (LinearMap.range (defect F γ))) (closedBall 0 1)

theorem isAddHaarMeasure_map_transverseAd {y : centralizerAlg F γ}
    (hreg : IsTransverselyRegular (F := F) y.property) :
    ((addHaar : Measure (LinearMap.range (defect F γ))).map
      (transverseAd (F := F) y.property)).IsAddHaarMeasure := by
  let E : LinearMap.range (defect F γ) ≃L[F] LinearMap.range (defect F γ) :=
    (LinearEquiv.ofBijective _ hreg).toContinuousLinearEquiv
  have hE : (E : LinearMap.range (defect F γ) → LinearMap.range (defect F γ)) =
      transverseAd (F := F) y.property := rfl
  rw [← hE]
  exact E.isAddHaarMeasure_map _

/-- At a transversally regular point, the transverse commutator multiplies additive Haar measure
by `transverseScale`, which is positive and finite. -/
theorem map_transverseAd_eq_smul {y : centralizerAlg F γ}
    (hreg : IsTransverselyRegular (F := F) y.property) :
    transverseScale y ≠ 0 ∧ transverseScale y ≠ ⊤ ∧
      (addHaar : Measure (LinearMap.range (defect F γ))).map (transverseAd (F := F) y.property) =
        transverseScale y • addHaar := by
  have := isAddHaarMeasure_map_transverseAd hreg
  obtain ⟨s, hs0, hstop, hs⟩ := exists_eq_smul_addHaar
    ((addHaar : Measure (LinearMap.range (defect F γ))).map (transverseAd (F := F) y.property))
    (addHaar : Measure (LinearMap.range (defect F γ)))
  have hB0 : (addHaar : Measure (LinearMap.range (defect F γ))) (closedBall 0 1) ≠ 0 :=
    (measure_closedBall_pos _ _ one_pos).ne'
  have hBtop : (addHaar : Measure (LinearMap.range (defect F γ))) (closedBall 0 1) ≠ ⊤ :=
    (isCompact_closedBall _ _).measure_ne_top
  have hscale : transverseScale y = s := by
    rw [transverseScale, hs, Measure.smul_apply, smul_eq_mul,
      ENNReal.mul_div_cancel_right hB0 hBtop]
  rw [hscale]
  exact ⟨hs0, hstop, hs⟩

theorem eventually_transverseScale_eq {y₀ : centralizerAlg F γ}
    (hreg : IsTransverselyRegular (F := F) y₀.property) :
    ∀ᶠ y in 𝓝 y₀, IsTransverselyRegular (F := F) y.property ∧
      transverseScale y = transverseScale y₀ :=
  (eventually_map_transverseAd y₀ hreg).mono fun y h =>
    ⟨h.1, by rw [transverseScale, transverseScale, h.2]⟩

theorem isOpen_transverseRegularSet : IsOpen (transverseRegularSet F γ) :=
  isOpen_iff_mem_nhds.2 fun y hy => (eventually_map_transverseAd y hy).mono fun _ h => h.1

variable (F) in
/-- The weight of the Weyl integration formula: the reciprocal of the Haar scaling factor of the
transverse commutator on the transversally regular points, and `0` elsewhere. -/
def transverseWeight (γ : Rˣ) : centralizerAlg F γ → ℝ≥0∞ :=
  (transverseRegularSet F γ).indicator fun y => (transverseScale y)⁻¹

theorem measurable_transverseWeight : Measurable (transverseWeight F γ) := by
  classical
  rw [transverseWeight, ← Set.piecewise_eq_indicator]
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const
    isOpen_transverseRegularSet.measurableSet
  intro y hy
  refine ContinuousAt.continuousWithinAt ?_
  refine (continuousAt_const (y := (transverseScale y)⁻¹)).congr ?_
  filter_upwards [eventually_transverseScale_eq hy] with z hz
  rw [hz.2]

end Scale

section Weyl

variable {γ : Rˣ} (hγ : IsRegularPosition F γ) (hcomm : ∀ a b : centralizerAlg F γ, a * b = b * a)
  [MeasurableSpace (LeftQuotient (torusGroup γ))] [BorelSpace (LeftQuotient (torusGroup γ))]

include hγ in
/-- **Weyl's integration formula for one centralizer**, in measure form: the Lie orbit map
pushes the product of a compatible quotient measure and an additive Haar measure on the
centralizer, weighted by `transverseWeight`, to a positive finite multiple of a
conjugation-invariant additive Haar measure restricted to the image of the regular part. The
multiple is the index of the torus in the normalizer of the centralizer times a constant `K`. -/
theorem map_withDensity_lieOrbitMap (μ : Measure Rˣ) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (μT : Measure (torusGroup γ)) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (torusGroup γ))) (hν : IsCompatible (torusGroup γ) μ μT ν)
    (μC : Measure (centralizerAlg F γ)) [μC.IsAddHaarMeasure] (μR : Measure R)
    [μR.IsAddHaarMeasure] (hconj : ∀ g : Rˣ, μR.map (unitConj g) = μR)
    (hfin : ((torusGroup γ).subgroupOf (cartanNormalizer F γ)).FiniteIndex) :
    ∃ K : ℝ≥0∞, K ≠ 0 ∧ K ≠ ⊤ ∧
      ((ν.prod μC).withDensity fun p => transverseWeight F γ p.2).map (lieOrbitMap hcomm) =
        ((((torusGroup γ).subgroupOf (cartanNormalizer F γ)).index : ℝ≥0∞) * K) •
          μR.restrict (lieOrbitMap hcomm '' lieRegularSource F γ) := by
  have : ProperSpace R := FiniteDimensional.proper F R
  have : SecondCountableTopology Rˣ :=
    Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  have : SecondCountableTopology (torusGroup γ) := IsInducing.subtypeVal.secondCountableTopology
  have : SecondCountableTopology (LeftQuotient (torusGroup γ)) :=
    _root_.Topology.IsOpenQuotientMap.secondCountableTopology
      (leftQuotient_isOpenQuotientMap (torusGroup γ))
  obtain ⟨K, hK0, hKtop, hloc⟩ :=
    exists_lieOrbitMap_localPushforward hγ hcomm μ μT ν hν μC μR hconj
  refine ⟨K, hK0, hKtop, ?_⟩
  set Xs := lieRegularSource F γ
  have hXo : IsOpen Xs := isOpen_transverseRegularSet.preimage continuous_snd
  have hXm : MeasurableSet Xs := hXo.measurableSet
  have hΦm : Measurable (lieOrbitMap hcomm) := (continuous_lieOrbitMap hcomm).measurable
  obtain ⟨w, hw⟩ : ∃ w : LeftQuotient (torusGroup γ) × centralizerAlg F γ → ℝ≥0∞,
      w = fun p => transverseWeight F γ p.2 := ⟨_, rfl⟩
  obtain ⟨μ', hμ'⟩ : ∃ m : Measure (LeftQuotient (torusGroup γ) × centralizerAlg F γ),
      m = (ν.prod μC).withDensity w := ⟨_, rfl⟩
  rw [← hw, ← hμ']
  have hwX : w = Xs.indicator fun p => (transverseScale p.2)⁻¹ := by
    rw [hw]
    funext p
    rfl
  have hμX : μ'.restrict Xs = μ' := by
    rw [hμ', restrict_withDensity hXm]
    conv_rhs => rw [hwX, withDensity_indicator hXm]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem hXm] with p hp
    rw [hwX, Set.indicator_of_mem hp]
  have hval : MeasurableEmbedding (Subtype.val : Xs → _) := MeasurableEmbedding.subtype_coe hXm
  let p : Xs → R := fun x => lieOrbitMap hcomm x.val
  have hpm : Measurable p := ((continuous_lieOrbitMap hcomm).comp continuous_subtype_val).measurable
  have hmapX : (μ'.comap Subtype.val).map (Subtype.val : Xs → _) = μ' := by
    rw [hval.map_comap, Subtype.range_coe, hμX]
  have hLHS : μ'.map (lieOrbitMap hcomm) = (μ'.comap Subtype.val).map p := by
    rw [show p = lieOrbitMap hcomm ∘ Subtype.val from rfl, ← Measure.map_map hΦm hval.measurable,
      hmapX]
  have hglue := map_eq_smul_restrict_range_of_locally p (μ'.comap Subtype.val) (K • μR) hpm
    (d := ((torusGroup γ).subgroupOf (cartanNormalizer F γ)).index) ?hlocal
    (Nat.pos_of_ne_zero hfin.index_ne_zero)
    (by
      rintro _ ⟨x₀, rfl⟩
      exact card_fiber_lieOrbitMap hγ hcomm x₀)
  · have hrange : range p = lieOrbitMap hcomm '' Xs := by
      change range (lieOrbitMap hcomm ∘ Subtype.val) = _
      rw [range_comp, Subtype.range_coe]
    rw [hLHS, hglue, hrange, Measure.restrict_smul, smul_smul]
  case hlocal =>
    rintro ⟨⟨q₀, y₀⟩, h₀⟩
    obtain ⟨g₀, rfl⟩ := Quotient.exists_rep q₀
    have hreg : IsTransverselyRegular (F := F) y₀.property := h₀
    set Sy : Set (centralizerAlg F γ) :=
      {y | IsTransverselyRegular (F := F) y.property ∧ transverseScale y = transverseScale y₀}
    have hSy : Sy ∈ 𝓝 y₀ := eventually_transverseScale_eq hreg
    have hN : Prod.snd ⁻¹' Sy ∈
        𝓝 ((leftQuotientMap (torusGroup γ) g₀, y₀) :
          LeftQuotient (torusGroup γ) × centralizerAlg F γ) :=
      continuous_snd.continuousAt.preimage_mem_nhds hSy
    obtain ⟨W, hWN, hWo, hmem, hemb, hWmap⟩ :=
      hloc g₀ y₀ hreg (transverseScale y₀) (map_transverseAd_eq_smul hreg).2.2 _ hN
    have hWX : W ⊆ Xs := fun q hq => (hWN hq).1
    refine ⟨Subtype.val ⁻¹' W, hmem, hWo.preimage continuous_subtype_val, ?_, ?_⟩
    · let h : (Subtype.val ⁻¹' W : Set Xs) ≃ₜ W :=
        { toFun := fun z => ⟨z.val.val, z.property⟩
          invFun := fun z => ⟨⟨z.val, hWX z.property⟩, z.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun :=
            (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
          continuous_invFun :=
            (continuous_subtype_val.subtype_mk _).subtype_mk _ }
      have hcomp : (fun z : (Subtype.val ⁻¹' W : Set Xs) => p z.val) =
          (fun z : W => lieOrbitMap hcomm z.val) ∘ h := rfl
      rw [hcomp]
      exact (hemb.comp h.isOpenEmbedding).measurableEmbedding
    · have h1 : ((μ'.comap Subtype.val).restrict (Subtype.val ⁻¹' W)).map
          (Subtype.val : Xs → _) = μ'.restrict W := by
        rw [← hval.restrict_map, hmapX]
      have h2 : μ'.restrict W = (transverseScale y₀)⁻¹ • (ν.prod μC).restrict W := by
        rw [hμ', restrict_withDensity hWo.measurableSet, ← withDensity_const]
        refine withDensity_congr_ae ?_
        filter_upwards [ae_restrict_mem hWo.measurableSet] with q hq
        have hq' := hWN hq
        rw [hw]
        change (transverseRegularSet F γ).indicator (fun y => (transverseScale y)⁻¹) q.2 = _
        rw [Set.indicator_of_mem (show q.2 ∈ transverseRegularSet F γ from hq'.1), hq'.2]
      have himg : p '' (Subtype.val ⁻¹' W) = lieOrbitMap hcomm '' W := by
        change (lieOrbitMap hcomm ∘ Subtype.val) '' _ = _
        rw [image_comp, Subtype.image_preimage_coe, inter_eq_right.2 hWX]
      rw [himg, show p = lieOrbitMap hcomm ∘ Subtype.val from rfl,
        ← Measure.map_map hΦm hval.measurable, h1, h2,
        Measure.map_smul _ hΦm.aemeasurable, hWmap, smul_smul, mul_comm K, ← mul_assoc,
        ENNReal.inv_mul_cancel (map_transverseAd_eq_smul hreg).1 (map_transverseAd_eq_smul hreg).2.1,
        one_mul, Measure.restrict_smul]

include hγ in
/-- **Weyl's integration formula for one centralizer**, for nonnegative measurable functions. -/
theorem lintegral_lieOrbitMap (μ : Measure Rˣ) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (μT : Measure (torusGroup γ)) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (torusGroup γ))) (hν : IsCompatible (torusGroup γ) μ μT ν)
    (μC : Measure (centralizerAlg F γ)) [μC.IsAddHaarMeasure] (μR : Measure R)
    [μR.IsAddHaarMeasure] (hconj : ∀ g : Rˣ, μR.map (unitConj g) = μR)
    (hfin : ((torusGroup γ).subgroupOf (cartanNormalizer F γ)).FiniteIndex) :
    ∃ K : ℝ≥0∞, K ≠ 0 ∧ K ≠ ⊤ ∧ ∀ f : R → ℝ≥0∞, Measurable f →
      ∫⁻ p, transverseWeight F γ p.2 * f (lieOrbitMap hcomm p) ∂(ν.prod μC) =
        (((torusGroup γ).subgroupOf (cartanNormalizer F γ)).index : ℝ≥0∞) * K *
          ∫⁻ x in lieOrbitMap hcomm '' lieRegularSource F γ, f x ∂μR := by
  obtain ⟨K, hK0, hKtop, hmap⟩ :=
    map_withDensity_lieOrbitMap hγ hcomm μ μT ν hν μC μR hconj hfin
  refine ⟨K, hK0, hKtop, fun f hf => ?_⟩
  have hΦm : Measurable (lieOrbitMap hcomm) := (continuous_lieOrbitMap hcomm).measurable
  have hwm : Measurable fun p : LeftQuotient (torusGroup γ) × centralizerAlg F γ =>
      transverseWeight F γ p.2 :=
    measurable_transverseWeight.comp measurable_snd
  calc ∫⁻ p, transverseWeight F γ p.2 * f (lieOrbitMap hcomm p) ∂(ν.prod μC)
      = ∫⁻ p, (f ∘ lieOrbitMap hcomm) p ∂((ν.prod μC).withDensity
          fun p => transverseWeight F γ p.2) :=
        (lintegral_withDensity_eq_lintegral_mul _ hwm (hf.comp hΦm)).symm
    _ = ∫⁻ x, f x ∂(((ν.prod μC).withDensity
          fun p => transverseWeight F γ p.2).map (lieOrbitMap hcomm)) :=
        (lintegral_map hf hΦm).symm
    _ = _ := by rw [hmap, lintegral_smul_measure, smul_eq_mul]

end Weyl

end Langlands.Analysis.WeylChart
