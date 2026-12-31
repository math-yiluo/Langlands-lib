import Langlands.Endoscopy.Weighted.PairCorootPosition
import Langlands.Endoscopy.Weighted.UnitBaseTransfer

/-! # Transfer for Levi discriminant order two and inducing order zero -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open GroupScheme Nonstandard CentralProjection RationalLie GeometricLie
open scoped ValuativeRel GroupScheme.Lie.FieldLie RationalLie GeometricLie
universe u v w t
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 13000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {D : BasedDatum} {S M : Set D.I}
    {Δ : Type t} [Group Δ] [Finite Δ] {δ : UnramifiedQuotient F Δ}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {Z : ToralPoint D (SeparableClosure F)}
local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
open LocalGalois.Separable

namespace LocalLieFamily
variable {τ : Δ →* D.datum.Aut} {C : LocalLevi δ τ M} (U : LocalLieFamily C e)
    {b : RegularParameter δ τ M}

/-- Integral parameters with rational Levi discriminant of order two. -/
def doubleBaseLocus : Set (RegularParameter δ τ M) :=
  {b | b.Integral ∧ FML.ord F (lieDiscriminant F (U.y b)) = 2}

theorem base_ord_iff (hz : toralOrbit M Z = b.val) (n : ℤ) :
    FML.ord F (lieDiscriminant F (U.y b)) = (n : WithTop ℤ) ↔
      ν (Z.productOn M) = ((n : ℝ) : WithTop ℝ) := by
  obtain ⟨_, hd⟩ := U.base_diagonalizes hz
  have hr := toralRegular_of_toralOrbit b hz
  have hx := hd.discriminant hr
  have hn := hr.rootProduct_ne_zero
  rw [← Z.productOn_mul_compl M] at hn
  have he := FML.ord_of_ne_zero F ((map_ne_zero (algebraMap F K)).mp
    (hx.trans_ne (left_ne_zero_of_mul hn)))
  rw [← hx, LocalField.algebraicExtensionAddValuation_base_of_ord_eq F K he,
    he, WithTop.coe_inj, WithTop.coe_inj, Int.cast_inj]

theorem mem_doubleBaseLocus_iff (hz : toralOrbit M Z = b.val) :
    b ∈ U.doubleBaseLocus ↔ b.Integral ∧ ν (Z.productOn M) = ((2 : ℝ) : WithTop ℝ) := by
  simpa only [doubleBaseLocus, Set.mem_ofPred_eq, WithTop.coe_ofNat, Int.cast_ofNat] using
    (and_congr_right (fun _ : b.Integral => U.base_ord_iff hz 2))

theorem exists_poleCoordinates (h : U.Integral) (hz : toralOrbit M Z = b.val)
    (hb : b ∈ U.doubleBaseLocus) (hu : ∀ x, Z x ∈ inertiaFixedField F)
    {i : D.I} (ht : ToralPoint.OnePair F Z M i 1) :
    ∃ (A : C.ToralModel) (P : U.PairPositions A b Z i), Nonempty P.PoleCoordinates := by
  obtain ⟨A⟩ := C.exists_toralModel h.pinning
  obtain ⟨P⟩ := U.pairPositions_nonempty (toralRegular_of_toralOrbit b hz)
    (U.pairDiagonalization h A hz hb.1 hu ht)
  exact ⟨A, P, P.poleCoordinates_nonempty h.pinning hb.2 (by rw [ht.order, WithTop.coe_one])⟩

end LocalLieFamily

namespace RootInduction
variable {Γ : Type v} [Group Γ] {ρ σ : Γ →* D.datum.Aut} (E : RootInduction ρ σ S M)
    (f : Δ →* Γ) {C : LocalLevi δ (σ.comp f) M} (U : LocalLieFamily C e)
    (p : ℕ) [Fact p.Prime] [CharP F p] (hw : ¬ p ∣ Nat.card D.datum.weylGroup)
    (h : U.Normalized) {b : RegularParameter δ (ρ.comp f) S}
local notation "bₘ" => E.localImage f b
local notation "χ" => Exists.choose (E.local_character f U b)

include hw in
theorem baseCount_of_two (hz : toralOrbit S Z = b.val) (hb : b.Integral)
    (hs : ν (Z.productOn S) = 0) (hm : ν (Z.productOn M) = ((2 : ℝ) : WithTop ℝ)) :
    U.baseCount h.integral.pinning h.standard (bₘ) (χ) = Nat.card 𝓀[F] := by
  have hx := E.localProjects f b Z hz
  have hm' := (U.mem_doubleBaseLocus_iff hx).mpr
    ⟨((bₘ).integral_iff hx).mpr ((b.integral_iff hz).mp hb), hm⟩
  obtain ⟨hu, i, hi, ht⟩ := E.onePair_of_two p hw hz hb hs hm
  have hv : ν (Z (D.datum.root i)) = 1 := ht.order.trans WithTop.coe_one
  obtain ⟨A, P, ⟨D₀⟩⟩ := U.exists_poleCoordinates h.integral hx hm' hu ht
  obtain ⟨r⟩ := E.localRootSquare f hz ht 2 (by norm_num)
  have ho := E.local_character_distinguished f U b
  by_cases hr : IsSquare r.value
  · exact D₀.sum_square (χ) hu hv h r hr ho
  obtain ⟨B⟩ := P.centralizerChart_nonempty hx
  obtain ⟨c, hc, -, -, hwc⟩ := E.classes_of_nonsquare f U B.toOrdinaryChart h.levi hz hi ht r hr
  have hW : IsUnit (Nat.card D.datum.weylGroup : K) := by
    rwa [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff K p]
  have hmemb := B.mem_torusSupport D₀ (fun j hj k hk => (E.levi_reflects j hj k).mpr hk)
    (fun g => E.levi.2 (f g)) hW hu hv ht r hr hc
  exact D₀.sum_nonsquare (χ) hu hv h r hr ho hmemb hwc

include hw in
theorem countTransfer_of_two
    {B : InducedDatum (ρ.comp f) (S := S) ⟨S, Set.Subset.rfl⟩} (Y : B.AtPlace δ e)
    (b : RegularParameter δ (ρ.comp f) S) (hz : toralOrbit S Z = b.val)
    (hb : b.Integral) (hs : ν (Z.productOn S) = 0)
    (hm : ν (Z.productOn M) = ((2 : ℝ) : WithTop ℝ)) : E.CountTransfer f U h Y b 1 := by
  have hu := ToralPoint.unit_of_productOn ((b.integral_iff hz).mp hb) hs
  have hy : Y.stableCount b = 1 := by
    apply Y.U.baseCount_of_single Y.normalized.integral.pinning Y.normalized.standard
      (B.restrict.map b) (fun _ => 1) (c := Y.U.distinguished (B.restrict.map b))
    refine Y.U.singleBaseOrbit_of_unit p (fun hp => hw (hp.trans B.quotientChart.weyl_card_dvd))
      Y.normalized.integral (fun i _ j _ => (B.roots _).mpr (B.index _).property)
      (B.restrict.map_rep hz) ((B.restrict.integral_iff b).mpr hb) ?_
    intro i hi
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, B.root]
    exact hu _ ((B.roots i).mp hi)
  rw [CountTransfer, hy, pow_one, mul_one]
  exact ⟨one_ne_zero, E.baseCount_of_two f U p hw h hz hb hs hm⟩

end RootInduction
end Langlands.Endoscopy.Weighted
