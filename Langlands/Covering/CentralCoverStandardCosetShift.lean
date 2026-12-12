import Langlands.Covering.CentralCoverHarishChandraComponents
import Langlands.Global.AdelicLocalFinitenessGroupData
import Langlands.Global.AdelicLocalFinitenessShiftPoints
import Langlands.Global.AdelicPositiveTorusSplitComponentProof
import Langlands.Global.AdelicStandardCosetShift

/-! # Positive torus translations on the lifted standard coset space -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Langlands.Covering.CentralCover.CoverStandardRadicalLifts

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints AdelicSubgroupPoints
  StandardConstantTerm StandardParabolicFamily WeightedSiegel

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {𝓕 : StandardParabolicFamily F G}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {σ : AdelicGroupPoints.rationalSubgroup F G →* E} (hσ : IsRationalLift π σ)

local notation "A" => AdelicGroupPoints F G
local notation "Idx" => StandardIndex F G 𝓕.i 𝓕.ν
local notation "U[" J "]" => standardUnipotent 𝓕.i 𝓕.ν (Subtype.val J)
local notation "V[" J "]" => adelicPoints F G U[J]
local notation "L[" J "]" => adelicPoints F G (standardLevi 𝓕.i 𝓕.ν (Subtype.val J))
local notation "p₀" => Standard.parabolicHom 𝓕.i 𝓕.ν ∅
local notation "ΓP" => parabolicPrincipalSubgroup F p₀
local notation "Λ" => MonoidHom.range (parabolicRationalLift σ p₀)

/-- A lift is Levi-normalizing if the base point has both radical normalization
properties and the lift commutes with the full preimage of the Levi. -/
def IsLiftedLeviNormalizingPoint (J : Idx) (b : E) : Prop :=
  𝓕.IsLeviNormalizingPoint J.1 (π b) ∧ ∀ x : E, π x ∈ L[J] → Commute b x

include hπ in
/-- The lift of a positive torus point trivial on the Levi roots commutes
with every lift of every adelic Levi point. -/
theorem isLiftedLeviNormalizingPoint_of_positiveTorus (J : Idx)
    (t : AdelicGroupPoints F 𝓕.T.toGrp) (ht : t ∈ PositiveRealTorus.intrinsicSubgroup F 𝓕.T)
    (htJ : ∀ β ∈ J.1, Lie.characterValue β t = 1)
    (b : E) (hb : π b = map F 𝓕.T.toGrp G 𝓕.i t) :
    IsLiftedLeviNormalizingPoint (π := π) J b := by
  let n := Nat.card π.ker
  let : Finite π.ker := hπ.finite_ker.to_subtype
  have hn : n ≠ 0 := Nat.card_pos.ne'
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hker (x : E) (hx : x ∈ π.ker) : x ^ n = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (π.ker.orderOf_dvd_natCard hx)
  have hT := 𝓕.maximalSplit.isSplitSubtorus.1
  obtain ⟨s, hs, hlog⟩ := PositiveRealTorus.exists_characterLog_eq hT
    ((n : ℝ)⁻¹ • characterLog F 𝓕.T.toGrp t)
  have hsJ (β) (hβ : β ∈ J.1) : Lie.characterValue β s = 1 := by
    apply characterValue_eq_one_of_characterLog_eq_zero hs
    have ht0 : characterLog F 𝓕.T.toGrp t β = 0 := by
      rw [PositiveRealTorus.characterLog_eq_log_characterValue, htJ β hβ, map_one]
      simp
    rw [hlog]
    change (n : ℝ)⁻¹ * characterLog F 𝓕.T.toGrp t β = 0
    rw [ht0, mul_zero]
  have hst : s ^ n = t := by
    apply PositiveRealTorus.eq_of_characterLog_eq hT (pow_mem hs _) ht
    have hpowlog : characterLog F 𝓕.T.toGrp (s ^ n) = n • characterLog F 𝓕.T.toGrp s :=
      congrArg Multiplicative.toAdd (map_pow (characterLogHom F 𝓕.T.toGrp) s n)
    rw [hpowlog, hlog, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ hnR, one_smul]
  obtain ⟨a, ha, haπ⟩ := positiveTorusSplitComponent F G 𝓕 J s hs hsJ
  obtain ⟨y, hy⟩ := hπ.surjective (map F 𝓕.T.toGrp G 𝓕.i s)
  have hproj : π (y ^ n) = π b := by rw [map_pow, hy, ← map_pow, hst, hb]
  have hcomm (x : E) (hx : π x ∈ L[J]) : Commute b x := by
    have hc : Commute (π y) (π x) := by
      rw [hy, ← haπ]
      exact 𝓕.commute_positiveSplitComponent_standardLevi ⟨a, ha⟩ J.2 subset_rfl hx
    have heq : π ((MulAut.conj x) y) = π y := by
      change π (x * y * x⁻¹) = π y
      rw [map_mul, map_mul, map_inv, ← hc.eq, mul_inv_cancel_right]
    have hp := pow_eq_of_map_eq_of_central_kernel n π hπ.ker_le_center hker heq
    rw [← map_pow] at hp
    have hyx : Commute (y ^ n) x := by
      change y ^ n * x = x * y ^ n
      calc
        y ^ n * x = (MulAut.conj x) (y ^ n) * x := by rw [hp]
        _ = x * y ^ n := by simp [MulAut.conj_apply, mul_assoc]
    let k := b / y ^ n
    have hk : k ∈ π.ker := by rw [MonoidHom.mem_ker, map_div, hproj, div_self']
    have hkx : Commute k x := (Subgroup.mem_center_iff.mp (hπ.ker_le_center hk) x).symm
    simpa only [k, div_mul_cancel] using hkx.mul_left hyx
  refine ⟨?_, hcomm⟩
  rw [hb]
  apply 𝓕.isLeviNormalizingPoint_torus t
  intro x hx
  obtain ⟨x', rfl⟩ := hπ.surjective x
  simpa only [map_mul, hb] using congrArg π (hcomm x' hx).eq

variable (j : CoverStandardRadicalLifts 𝓕 π σ)

/-- The join of the lifted rational minimal parabolic and the lifted adelic radical. -/
def coverCosetSubgroup (J : Idx) : Subgroup E :=
  Λ ⊔ (j.lift J).range

include hσ in
theorem coverCosetSubgroup_le_comap (J : Idx) :
    j.coverCosetSubgroup J ≤ (cosetSubgroup F G 𝓕.i 𝓕.ν J.1).comap π := by
  apply sup_le
  · rintro _ ⟨q, rfl⟩
    change π (parabolicRationalLift σ p₀ q) ∈ cosetSubgroup F G 𝓕.i 𝓕.ν J.1
    rw [show π (parabolicRationalLift σ p₀ q) = q.val from
      hσ ⟨q.val, parabolicPrincipalSubgroup_le F p₀ q.property⟩]
    apply Subgroup.mem_sup_left
    rw [← parabolicPrincipalSubgroup_eq_minimalParabolicImage F 𝓕.i 𝓕.ν]
    exact q.property
  · rintro _ ⟨w, rfl⟩
    change π (j.lift J w) ∈ cosetSubgroup F G 𝓕.i 𝓕.ν J.1
    rw [(j.isLift J).lift]
    exact Subgroup.mem_sup_right w.property

include hπ in
private theorem conj_mem_lift_range (J : Idx) (b : E)
    (hb : 𝓕.IsLeviNormalizingPoint J.1 (π b)) (w : V[J]) :
    b * j.lift J w * b⁻¹ ∈ (j.lift J).range := by
  let : LocallyCompactSpace V[J] :=
    (isClosed_adelicPoints_standardUnipotent F G 𝓕.i 𝓕.ν J.1).locallyCompactSpace
  let c := conjPoints F G (π b) hb.2.1 hb.2.2
  let s := j.lift J
  have heq : π.comp (s.comp c.toMonoidHom) = π.comp ((MulAut.conj b).toMonoidHom.comp s) := by
    apply MonoidHom.ext
    intro z
    change π (s (c z)) = π (b * s z * b⁻¹)
    rw [(j.isLift J).lift, map_mul, map_mul, map_inv, (j.isLift J).lift]
    rfl
  have hpow : Function.Surjective (fun z : V[J] => z ^ Nat.card π.ker) := by
    let : Finite π.ker := hπ.finite_ker.to_subtype
    let u := Standard.unipotentHom 𝓕.i 𝓕.ν J.1
    let : IsClosedImmersion u.hom.hom.left := Standard.isClosedSubgroup_unipotentHom 𝓕.i 𝓕.ν J.1
    let : IsAffine (Standard.unipotentScheme 𝓕.i 𝓕.ν J.1).X.left :=
      isAffine_of_isAffineHom u.hom.hom.left
    let : Smooth (Standard.unipotentScheme 𝓕.i 𝓕.ν J.1).X.hom :=
      smooth_standardUnipotentScheme 𝓕.i 𝓕.ν 𝓕.connectedReductive 𝓕.maximalSplit 𝓕.generic J.1 J.2
    rw [standardUnipotent_eq_range F G 𝓕.i 𝓕.ν J.1]
    exact pow_surjective_adelicImage_of_isUnipotent u
      (RepresentationGrowth.isUnipotent_standardUnipotentScheme F G 𝓕.T 𝓕.i 𝓕.ν
        𝓕.connectedReductive 𝓕.maximalSplit 𝓕.generic J.1 J.2) inferInstance _ Nat.card_pos
  exact ⟨c w, DFunLike.congr_fun (hπ.eq_of_comp_eq_of_power_surjective hpow heq) w⟩

include hπ hσ in
theorem conj_mem_coverCosetSubgroup (J : Idx) (b : E)
    (hb : IsLiftedLeviNormalizingPoint (π := π) J b)
    {x : E} (hx : x ∈ j.coverCosetSubgroup J) :
    b * x * b⁻¹ ∈ j.coverCosetSubgroup J := by
  let H := j.coverCosetSubgroup J
  let c := (MulAut.conj b).toMonoidHom
  have hjoin : H ≤ H.comap c := by
    apply sup_le
    · rintro _ ⟨q, rfl⟩
      have hΛ₀ := parabolicPrincipalSubgroup_eq_minimalParabolicImage F 𝓕.i 𝓕.ν
      have hq : q.val ∈ minimalParabolicImage F G 𝓕.i 𝓕.ν := hΛ₀ ▸ q.property
      obtain ⟨a, w, hfac⟩ := exists_leviPart_mul F G 𝓕.i 𝓕.ν (hG := 𝓕.connectedReductive)
        (hi := 𝓕.maximalSplit) (hν := 𝓕.generic) J.2 hq
      let a₀ : ΓP := ⟨a.val, hΛ₀.symm ▸ a.property.1⟩
      have hw : w.val.val ∈ minimalParabolicImage F G 𝓕.i 𝓕.ν :=
        rationalSubgroup_standardUnipotent_le F G 𝓕.i 𝓕.ν (hG := 𝓕.connectedReductive)
          (hi := 𝓕.maximalSplit) (hν := 𝓕.generic) J.1 J.2 w.val w.property
      let w₀ : ΓP := ⟨w.val.val, hΛ₀.symm ▸ hw⟩
      let s := parabolicRationalLift σ p₀
      have hqfac : q = a₀ * w₀ := Subtype.ext hfac
      have hjw : j.lift J w.val = s w₀ :=
        (j.isLift J).rational w.val (parabolicPrincipalSubgroup_le F p₀ w₀.property)
      have haπ : π (s a₀) = a.val :=
        hσ ⟨a₀.val, parabolicPrincipalSubgroup_le F p₀ a₀.property⟩
      have hac := (hb.2 (s a₀) (by rw [haπ]; exact a.property.2)).eq
      change b * s q * b⁻¹ ∈ H
      rw [hqfac, map_mul, ← hjw, ← mul_assoc b, hac]
      have heq : (s a₀ * b) * j.lift J w.val * b⁻¹ =
          s a₀ * (b * j.lift J w.val * b⁻¹) := by simp only [mul_assoc]
      rw [heq]
      exact H.mul_mem (Subgroup.mem_sup_left ⟨a₀, rfl⟩)
        (Subgroup.mem_sup_right (j.conj_mem_lift_range hπ J b hb.1 w.val))
    · rintro _ ⟨w, rfl⟩
      exact Subgroup.mem_sup_right (j.conj_mem_lift_range hπ J b hb.1 w)
  exact hjoin hx

/-- Positive torus points trivial on the Levi roots give translations on the
quotient by the lifted rational minimal parabolic and adelic radical. -/
def CoverPositiveTorusCosetShiftStatement : Prop :=
  have := ‹IsTopologicalGroup E›;
  IsFiniteCentralCovering π → IsRationalLift π σ →
  ∀ (J : Idx) (t : AdelicGroupPoints F 𝓕.T.toGrp),
    t ∈ PositiveRealTorus.intrinsicSubgroup F 𝓕.T →
    (∀ β ∈ J.1, Lie.characterValue β t = 1) →
    ∀ b : E, π b = map F 𝓕.T.toGrp G 𝓕.i t →
      IsLiftedLeviNormalizingPoint (π := π) J b ∧
      ∀ x ∈ j.coverCosetSubgroup J, b * x * b⁻¹ ∈ j.coverCosetSubgroup J

theorem coverPositiveTorusCosetShift : j.CoverPositiveTorusCosetShiftStatement := by
  intro hπ hσ J t ht htJ b hb
  have hb' := isLiftedLeviNormalizingPoint_of_positiveTorus hπ J t ht htJ b hb
  exact ⟨hb', fun _ hx => j.conj_mem_coverCosetSubgroup hπ hσ J b hb' hx⟩

end Langlands.Covering.CentralCover.CoverStandardRadicalLifts
