import Langlands.Endoscopy.Generic.EvenFiltration
import Langlands.Endoscopy.Generic.OrdinaryFiltrationProof
import Langlands.Endoscopy.Generic.EvenProjectionProof
import Langlands.Endoscopy.Generic.EvenDirectionsProof
import Langlands.Endoscopy.Generic.AdjointChartProof
import Langlands.Endoscopy.Generic.EvenActionProof

/-! # Contraction in the rational levels and the even orthogonal filtration -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory Filter Tempered Whittaker
open EvenOrthogonal EvenShift
open scoped _root_.Topology
universe v

namespace EvenFiltration
section Contraction
variable {F : Type} [NontriviallyNormedField F] {m : ℕ} {d : Fˣ}
    {a : Fˣ →* evenPoints m d}
    (ha : ∀ (t : Fˣ) (X : Matrix (Index m) (Index m) F) i j,
      ((a t).val.val * X * ((a t)⁻¹).val.val) i j =
        ((t ^ (2 * level i) / t ^ (2 * level j) : Fˣ) : F) * X i j)
include ha

private theorem entry (t : Fˣ) (X : Matrix (Index m) (Index m) F) (j k : Index m)
    (h : level j ≤ level k) :
    (((a t)⁻¹).val.val * X * (a t).val.val) j k =
      (t : F) ^ (2 * level k - 2 * level j) * X j k := by
  have hx := ha t⁻¹ X j k
  rw [map_inv, inv_inv, inv_pow, inv_pow, inv_div_inv, Units.val_div_eq_div_val,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, div_eq_mul_inv,
    ← pow_sub₀ _ t.ne_zero (Nat.mul_le_mul_left 2 h)] at hx
  exact hx

private theorem contracts_val [CharZero F] (s : Fˣ) (hs : ‖(s : F)‖ < 1)
    (u : evenUnipotent m d) :
    Tendsto (fun n : ℕ => ((a (s ^ n))⁻¹).val.val * u.val.val.val * (a (s ^ n)).val.val)
      atTop (𝓝 (1 : Matrix (Index m) (Index m) F)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_pi_nhds.mpr
  intro k
  by_cases h : level j < level k
  · have ht : Tendsto (fun n : ℕ => ((s ^ n : Fˣ) : F)) atTop (𝓝 0) := by
      simp only [Units.val_pow_eq_pow_val]
      exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one hs
    rw [Matrix.one_apply_ne (show j ≠ k from fun he => h.ne (congrArg _ he))]
    have hp := (ht.pow (2 * level k - 2 * level j)).mul_const (u.val.val.val j k)
    rw [zero_pow (by omega), zero_mul] at hp
    exact hp.congr' (Eventually.of_forall fun n => (entry ha (s ^ n) u.val.val.val j k h.le).symm)
  · have hu := (EvenDatum.mem u.val).mp u.property j k (le_of_not_gt h)
    have he (t : Fˣ) : (((a t)⁻¹).val.val * u.val.val.val * (a t).val.val) j k =
        (1 : Matrix _ _ F) j k := by
      have hw := ha t⁻¹ u.val.val.val j k
      rw [map_inv, inv_inv, hu] at hw
      rw [hw]
      by_cases h' : j = k
      · subst k
        rw [div_self', Units.val_one, one_mul]
      · rw [Matrix.one_apply_ne h', mul_zero]
    simp only [he]
    exact tendsto_const_nhds

private theorem contracts [CharZero F] (s : Fˣ) (hs : ‖(s : F)‖ < 1)
    (u : evenUnipotent m d) :
    Tendsto (fun n : ℕ => (a (s ^ n))⁻¹ * u.val * a (s ^ n)) atTop (𝓝 1) := by
  apply tendsto_subtype_rng.mpr
  apply Units.isEmbedding_embedProduct.tendsto_nhds_iff.mpr
  apply Tendsto.prodMk_nhds
  · exact contracts_val ha s hs u
  · change Tendsto (fun n : ℕ => MulOpposite.op
      (((a (s ^ n))⁻¹ * u.val * a (s ^ n))⁻¹).val.val) atTop
        (𝓝 (MulOpposite.op (1 : Matrix (Index m) (Index m) F)))
    simp only [mul_inv_rev, inv_inv, ← mul_assoc]
    exact (MulOpposite.continuous_op.tendsto _).comp (contracts_val ha s hs u⁻¹)

open scoped _root_.Matrix.Norms.Elementwise in
private theorem estimates (t : Fˣ) (ht : ‖(t : F)‖ ≤ 1) (X : Matrix (Index m) (Index m) F) :
    ((∀ j k, level k ≤ level j → X j k = 0) →
      ‖(a t⁻¹).val.val * X * ((a t⁻¹)⁻¹).val.val‖ ≤ ‖(t : F)‖ ^ 2 * ‖X‖) ∧
    ((∀ j k, level j < level k → X j k = 0) →
      ‖(a t).val.val * X * ((a t)⁻¹).val.val‖ ≤ ‖X‖) := by
  constructor
  · intro h
    apply (Matrix.norm_le_iff (by positivity)).mpr
    intro j k
    rcases le_or_gt (level k) (level j) with hkj | hjk
    · rw [ha, h j k hkj, mul_zero, norm_zero]; positivity
    rw [map_inv, inv_inv, entry ha t X j k hjk.le, norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) ht (by omega))
      (Matrix.norm_entry_le_entrywise_sup_norm X) (norm_nonneg _) (sq_nonneg _)
  · intro h
    apply (Matrix.norm_le_iff (norm_nonneg _)).mpr
    intro j k
    rw [ha]
    rcases lt_or_ge (level j) (level k) with hjk | hkj
    · rw [h j k hjk, mul_zero, norm_zero]; exact norm_nonneg _
    rw [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      div_eq_mul_inv, ← pow_sub₀ _ t.ne_zero (Nat.mul_le_mul_left 2 hkj), norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)).trans
      (Matrix.norm_entry_le_entrywise_sup_norm X)
end Contraction

private theorem phase {F : Type} [Field F] [CharZero F] [TopologicalSpace F]
    [IsTopologicalRing F] (ψ : UnitaryAdditiveCharacter F)
    {Y : Type} [AddCommGroup Y] [Module F Y] (β : LinearMap.BilinForm F Y)
    (x y : Y) (t : Fˣ) :
    (Circle.toUnits (ψ ((((t ^ 2)⁻¹ : Fˣ) : F) * β x y)))⁻¹ = inversePhase ψ β x t y := by
  rw [← map_inv]
  change _ = Circle.toUnits (ψ.toAddChar (β (-((t ^ 2)⁻¹ • x)) y))
  rw [map_neg, LinearMap.neg_apply, AddChar.map_neg_eq_inv, Units.smul_def, map_smul,
    LinearMap.smul_apply, smul_eq_mul]

end EvenFiltration
open EvenFiltration
open scoped _root_.Matrix.Norms.Elementwise

set_option maxHeartbeats 1600000 in
theorem evenFiltration : EvenFiltrationStatement.{v} := by
  intro F _ _ _ _ _ m d ψ c G Y U χ β
  let := evenLinearAdjoint m d
  intro hmt e he h₁ hexp
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let : ProperSpace F := .of_locallyCompactSpace F
  let N := Matrix (Index m) (Index m) F
  let ringN : NormedRing N :=
    { (Matrix.normedAddCommGroup : NormedAddCommGroup N),
      (inferInstance : Ring N) with norm_mul_le := UltrametricMatrix.norm_mul_le }
  let _ : NormedAlgebra F N :=
    { (inferInstance : Algebra F N) with norm_smul_le := fun r B => (norm_smul r B).le }
  have : @CompleteSpace N ringN.toUniformSpace :=
    inferInstanceAs (CompleteSpace (Index m → Index m → F))
  have : @IsUltrametricDist N ringN.toDist :=
    inferInstanceAs (IsUltrametricDist (Index m → Index m → F))
  obtain ⟨hs, hn, _, _, heq⟩ := (adjointChart F c).1 m d
  obtain ⟨x,b,D,q₀,hx,hnil,hnz,hneg,hb,hd,hq,hβ,hbr,hqq,hsk,hpol,hker,hzero⟩ :=
    evenProjection.{v} F m d c
  let q : Y →L[F] Y := LinearMap.toContinuousLinearMap q₀
  let Q := evenOpposite m d
  obtain ⟨_,hU,hQ,_,_,hχ⟩ := evenDatum F m d
  obtain ⟨α,hwt,hnear⟩ := evenDirections F m d
  have hc := (hχ ψ c).1
  refine ⟨hU,hc,?_⟩
  have hup (y : Y) : (∀ j k, level k ≤ level j → y.val j k = 0) ↔ q y = y := by
    constructor
    · intro h
      apply Subtype.ext
      ext j k
      change (q₀ y).val j k = _
      rw [hq]
      split
      · rfl
      · exact (h j k (by omega)).symm
    · intro h j k hjk
      have he' := hq y j k
      change q₀ y = y at h
      rw [h, ite_eq_right (not_lt.mpr hjk)] at he'
      exact he'
  have hlo (y : Y) : (∀ j k, level j < level k → y.val j k = 0) ↔ q y = 0 := by
    constructor
    · intro h
      apply Subtype.ext
      ext j k
      change (q₀ y).val j k = 0
      rw [hq]
      split
      · exact h j k ‹_›
      · rfl
    · intro h j k hjk
      have he' := hq y j k
      change q₀ y = 0 at h
      rw [h, ite_eq_left hjk] at he'
      exact he'.symm
  have hdir : ∀ᶠ y in 𝓝 (0 : Y), ∀ t : Fˣ,
      let g := α t * e y * (α t)⁻¹
      (g ∈ U ↔ q y = y) ∧ (g ∈ Q ↔ q y = 0) ∧
      ∀ u : U, g = u.val → (χ u)⁻¹ = inversePhase ψ β x t y := by
    have hsrc : ∀ᶠ y in 𝓝 (0 : Y), y ∈ e.source := e.open_source.mem_nhds he
    have ht : Tendsto (fun y : Y => y.val) (𝓝 0) (𝓝 0) := continuous_subtype_val.tendsto _
    filter_upwards [hsrc, ht.eventually hnear] with y hy hy'
    intro t
    obtain ⟨hu,hl,hval⟩ := hy' (e y) (hexp y hy) t
    refine ⟨hu.trans (hup y), hl.trans (hlo y), ?_⟩
    intro u hu'
    have h := phase ψ β x y t
    rw [hβ] at h
    exact (congrArg Inv.inv (hval ψ c u hu')).trans h
  obtain ⟨_, _, _, hact, hcomm, _⟩ := evenAction F m d
  let A (t : Fˣ) : Y →L[F] Y :=
    { toFun := fun y => α t • y
      map_add' := fun y z => smul_add (α t) y z
      map_smul' := fun r y => smul_comm (α t) r y
      cont := continuous_const_smul (α t) }
  have hnorm (t : Fˣ) (ht : ‖(t : F)‖ ≤ 1) (y : Y) :
      (q y = y → ‖A t⁻¹ y‖ ≤ ‖(t : F)‖ ^ 2 * (1 * ‖y‖)) ∧
      (q y = 0 → ‖A t y‖ ≤ 1 * ‖y‖) := by
    rw [one_mul]
    exact ⟨fun h => (estimates hwt t ht y.val).1 ((hup y).mpr h),
      fun h => (estimates hwt t ht y.val).2 ((hlo y).mpr h)⟩
  let ρ : G →* N := (Units.coeHom N).comp G.subtype
  have hρ : Function.Injective ρ := fun _ _ h => Subtype.ext (Units.ext h)
  obtain ⟨L, s, ho, hlc, _, ht, hm, htests⟩ := @ordinaryFiltration F _ _ _ _ _ _ Y _ _ _ hmt
    G _ _ _ _ N _ _ _ _ Y.subtypeL ρ e ψ β hs hn x b D q
    U Q χ α A 1 Topology.IsEmbedding.subtypeVal hρ he h₁ hexp hb hbr hqq hsk hpol hker hzero
      hU hQ hc one_pos (fun t => heq e hexp (α t)) hdir hnorm (contracts hwt)
  refine ⟨x,D,L,s,hs,hn,hx,hnil,hnz,hneg,hd,ho,hlc,hm,ht,?_⟩
  intro _ _ _ _ μ _ _ dY R r
  exact htests μ dY R r

end Langlands.Endoscopy.Generic
