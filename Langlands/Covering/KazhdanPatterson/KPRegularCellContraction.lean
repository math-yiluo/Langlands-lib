import Langlands.Covering.KazhdanPatterson.KPRegularCellProjection
import Langlands.Covering.KazhdanPatterson.CoveredBlockIwahori
import Langlands.Representation.Jacquet.PrincipalLevelBorelStableImage

/-! # Jacquet contraction at diagonal reduction level -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa JacquetLanglands
open BaseChange Jacquet CharZeroLocalField Conductor Filter
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap)
open scoped _root_.Topology
attribute [local instance] trivialCoefficientAction LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
local notation "v" => ValuativeRel.valuation F
local notation "G" => GeneralLinear (r + 1) F
local notation "B" => singletons (r + 1)
set_option quotPrecheck false in
local notation "I" => (B).leviCongruenceOpenSubgroup F
local notation "T" => Fin (r + 1) → Fˣ
set_option quotPrecheck false in
local notation "M" => (B).leviSubgroup F
set_option quotPrecheck false in
local notation "N" => (B).unipotentSubgroup F
set_option quotPrecheck false in
local notation "O" => (B).oppositeUnipotentSubgroup F

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem comm (a : T) {m : G} (hm : m ∈ M) : Commute (diagonalUnits a) m := by
  obtain ⟨b, hb⟩ := exists_diagonal_of_mem_singletons_leviSubgroup F hm
  rw [show m = diagonalUnits b from Units.ext (by rw [diagonalUnits_val]; exact hb)]
  exact (Commute.all a b).map diagonalUnits

/-- Diagonal representative as an element of the center of the linear Levi. -/
def kpCellDiagonal (a : T) : Subgroup.center (M) :=
  ⟨⟨diagonalUnits a, ⟨singletonLevi F a, leviEmbedding_singletonLevi_eq_diagonalUnits a⟩⟩,
    Subgroup.mem_center_iff.mpr fun m => Subtype.ext (comm a m.property).symm.eq⟩

/-- Enlarging the first principal level by integral diagonals preserves contraction. -/
theorem kpRegularCell_contraction {a : T} (ha : StrictMono (fun i => v (a i : F))) :
    IsIwahoriContraction I N M O (diagonalUnits a) := by
  have h := principalLevelBorelContraction a ha Nat.one_pos
  have hu : (I).toSubgroup ⊓ N = (principalLevelOpenSubgroup F r 1).toSubgroup ⊓ N :=
    (B).leviCongruenceSubgroup_inf_upper F
  have hl : (I).toSubgroup ⊓ O = (principalLevelOpenSubgroup F r 1).toSubgroup ⊓ O :=
    (B).leviCongruenceSubgroup_inf_lower F
  refine ⟨h.mem_levi, fun _ => (B).exists_leviCongruence_factor F, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hu] at hx ⊢
    exact h.upper x hx
  · intro x hx
    rw [mul_assoc, (comm a hx.2).symm.eq, inv_mul_cancel_left]
    exact hx
  · intro x hx
    rw [hl] at hx ⊢
    exact h.lower x hx
  · intro x hx
    obtain ⟨k, hk⟩ := h.exhaust x hx
    exact ⟨k, (B).principalLevel_le_leviCongruenceSubgroup F hk⟩
  intro L
  obtain ⟨k, hk⟩ := h.contract L
  exact ⟨k, fun x hx => hk x (hl ▸ hx)⟩

variable (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ))

/-- The diagonal power lift is central in the covered Levi. -/
def kpCoveredCellDiagonal (a : T) : Subgroup.center (leviPreimage B σ) := by
  refine ⟨⟨kpNthPowerLift σ n (diagonalUnits a), ?_⟩, ?_⟩
  · change projection σ _ ∈ M
    rw [projection_kpNthPowerLift]
    exact pow_mem (kpCellDiagonal a).val.property n
  · apply Subgroup.mem_center_iff.mpr
    intro m
    apply Subtype.ext
    exact (pow_commute_of_commute_projection σ
      (w := sectionMap σ (diagonalUnits a)) (m := m.val) (comm a m.property)).symm.eq

private theorem section_mem (hD : (I).toSubgroup ≤ D.base.toSubgroup)
    (hnp : n.Coprime (residueChar F)) {U : Subgroup G} (s : U →* σ.Extension)
    (hs : ∀ u, projection σ (s u) = u.val) (hc : @Continuous U σ.Extension _ D.topology s)
    (hU : (I).toSubgroup ⊓ U = principalLevelSubgroup F r 1 ⊓ U)
    (u : U) (hu : u.val ∈ I) : s u ∈ D.lift.range := by
  let _ := D.topology
  let _ := D.isTopologicalGroup
  have hj : u.val ∈ principalLevelSubgroup F r 1 :=
    (show u.val ∈ principalLevelSubgroup F r 1 ⊓ U by rw [← hU]; exact ⟨hu, u.property⟩).1
  have ht : Tendsto (fun j : ℕ => u ^ (residueChar F ^ j)) atTop (𝓝 1) := by
    apply tendsto_subtype_rng.mpr
    simp only [Subgroup.coe_pow, Subgroup.coe_one]
    rw [principalLevelSubgroup, pow_one] at hj
    obtain ⟨y, hy, he⟩ := hj
    rw [← he]
    exact tendsto_residueChar_powers_of_reduction_eq_one y hy
  have ht' : Tendsto (fun j : ℕ => s u ^ (residueChar F ^ j)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, map_pow, map_one] using (hc.tendsto 1).comp ht
  obtain ⟨z, hz, he⟩ := D.exists_projection_eq_of_mem I hD hu
  have hA (z : rootsOfUnity n F) : z ^ n = 1 := Subtype.ext z.property
  have h : s u ^ n ∈ D.liftSubgroup I := by
    rw [pow_eq_kpNthPowerLift σ hA, hs, ← he, ← pow_eq_kpNthPowerLift σ hA]
    exact pow_mem hz n
  exact ((D.mem_liftSubgroup_iff I _).mp
    ((pow_mem_openSubgroup_iff_of_tendsto_coprime (D.liftOpenSubgroup I) hnp ht').mp h)).1

/-- Both canonical radical splittings give the prescribed local lifts at
diagonal reduction level in tame degree. Thus the power lift contracts this level. -/
theorem kpCoveredRegularCell_contraction (hn : (n : F) ≠ 0)
    (hD : (I).toSubgroup ≤ D.base.toSubgroup) (hnp : n.Coprime (residueChar F))
    {a : T} (ha : StrictMono (fun i => v (a i : F))) : letI := D.topology
    IsIwahoriContraction (D.liftOpenSubgroup I) (kpParabolicTriple σ D hn B).U
      (leviPreimage B σ) (kpOppositeParabolicTriple σ D hn B).U (kpCoveredCellDiagonal σ a).val.val := by
  let _ := D.topology
  let _ := D.isTopologicalGroup
  let _ := LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  have hs := section_mem σ D hD hnp _ (projection_kpRadicalSection σ hn B)
    (continuous_kpRadicalSection σ D hn B) ((B).leviCongruenceSubgroup_inf_upper F)
  have ht := section_mem σ D hD hnp _ (projection_kpOppositeRadicalSection σ hn B)
    (continuous_kpOppositeRadicalSection σ D hn B) ((B).leviCongruenceSubgroup_inf_lower F)
  let t := kpCoveredCellDiagonal σ a
  refine D.lift_isIwahoriContraction I _ _ (projection_kpRadicalSection σ hn B)
    (projection_kpOppositeRadicalSection σ hn B) hs ht NonarchimedeanGroup.is_nonarchimedean hD
    (continuous_kpOppositeRadicalSection σ D hn B) (kpParabolicTriple σ D hn B).normalizes
    (kpOppositeParabolicTriple σ D hn B).normalizes t.val.property
    (fun m hm => congrArg Subtype.val (Subgroup.mem_center_iff.mp t.property ⟨m, hm⟩)) ?_
  have hp : projection σ t.val.val = diagonalUnits (a ^ n) := by
    change projection σ (kpNthPowerLift σ n _) = _
    rw [projection_kpNthPowerLift, map_pow]
  rw [hp]
  apply kpRegularCell_contraction
  intro i j hij
  simp only [Pi.pow_apply, Units.val_pow_eq_pow_val, map_pow]
  exact pow_lt_pow_left₀ (ha hij) zero_le (fun e => hn (by rw [e, Nat.cast_zero]))

end Langlands.KazhdanPatterson
