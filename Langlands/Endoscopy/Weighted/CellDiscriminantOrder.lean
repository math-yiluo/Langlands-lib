import Langlands.Endoscopy.Weighted.PlaceClassLabels
import Langlands.Endoscopy.Weighted.DiagonalRetainedOrder

/-! # Local discriminant exponents of integral chamber cells -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard LocalField GroupScheme Ngo
open scoped ValuativeRel RationalLie CategoryTheory.MonObj
universe u t v' v w a b c
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 200000

variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum.{a,b,c}}
    {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I} {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}

namespace LocalLieFamily
attribute [local instance] actualDescentPointTop descentPointGroup actualDescentLieTop
variable (U : LocalLieFamily C e) {b : RegularParameter π ρ S}
    {Y : ToralPoint D (SeparableClosure F)}

local notation "ν" => algebraicExtensionAddValuation F (SeparableClosure F)

theorem halfDensity_sq_mul_pow (hy : toralOrbit S Y = b.val) {n : ℕ}
    (hv : ν Y.rootProduct = ((n : ℝ) : WithTop ℝ)) :
    U.halfDensity b ^ 2 * (residueCardinality F : ℝ) ^ n = 1 := by
  have hr := toralRegular_of_toralOrbit b hy
  obtain ⟨A⟩ := OrdinaryChart.nonempty U (GeometricLie.weylUnitCentralizer _ C.P.toSplitPinning) b Y hy
  have hx := A.discriminant hr (U.distinguished b)
  have hn := FML.ord_of_ne_zero F ((map_ne_zero (algebraMap F (SeparableClosure F))).mp
    (hx.trans_ne hr.rootProduct_ne_zero))
  rw [← hx, algebraicExtensionAddValuation_base_of_ord_eq F _ hn, WithTop.coe_inj,
    ← Int.cast_natCast, Int.cast_inj] at hv
  have hq : (0 : ℝ) < residueCardinality F := by
    exact_mod_cast (Nat.zero_lt_one.trans (residueCardinality_gt_one F))
  rw [halfDensity, lieDiscriminantFactor, Real.sq_sqrt ((residueNormalizedAbsoluteValue F).nonneg _),
    residueNormalizedAbsoluteValue_of_ord_eq F (hn.trans (congrArg _ hv)), zpow_neg,
    zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hq.ne')]

include U in
theorem exists_cellOrder (hb : b.Integral) :
    ∃ n : ℕ, ∀ Z : ToralPoint D (SeparableClosure F), toralOrbit S Z = b.val →
      ν Z.rootProduct = ((n : ℝ) : WithTop ℝ) := by
  obtain ⟨Z, hz, hr⟩ := b.property.1
  obtain ⟨a, d, ha, hd⟩ := RegularParameter.integralRootOrders hb hz
    (R := Set.univ) (fun _ _ _ _ => Set.mem_univ _) (Set.subset_univ _)
  obtain ⟨A⟩ := OrdinaryChart.nonempty U (GeometricLie.weylUnitCentralizer _ C.P.toSplitPinning) b Z hz
  refine ⟨a + 2 * d, fun Y hy => ?_⟩
  obtain ⟨B⟩ := OrdinaryChart.nonempty U (GeometricLie.weylUnitCentralizer _ C.P.toSplitPinning) b Y hy
  rw [← B.discriminant (toralRegular_of_toralOrbit b hy) (U.distinguished b), A.discriminant hr,
    ← Z.productOn_mul_compl Set.univ, AddValuation.map_mul, ha, hd, ← WithTop.coe_add,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

/-- Order of the full discriminant on the stable parameter. -/
def cellOrder (hb : b.Integral) : ℕ := (U.exists_cellOrder hb).choose

theorem cellOrder_eq (hb : b.Integral) (hy : toralOrbit S Y = b.val) :
    ((U.cellOrder hb : ℝ) : WithTop ℝ) = ν Y.rootProduct :=
  ((U.exists_cellOrder hb).choose_spec Y hy).symm

theorem halfDensity_sq (hb : b.Integral) :
    U.halfDensity b ^ 2 * (residueCardinality F : ℝ) ^ U.cellOrder hb = 1 := by
  obtain ⟨Y, hy, _⟩ := b.property.1
  exact U.halfDensity_sq_mul_pow hy (U.cellOrder_eq hb hy).symm

end LocalLieFamily

namespace RootInduction
variable {E : RootInduction ρ σ S M} {A : InducedDiagram E} (L : E.LocalData A π e)
    {b : RegularParameter π ρ S}

theorem DiagonalModel.retained_cellOrder {r : ℕ} [NeZero r] {B : E.DiagonalModel π r}
    {Z : ToralPoint D (SeparableClosure F)} {N m : ℕ} {J : B.Jet Z N}
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (hx : J.Sections m x)
    (hb : B.Represents x b) (hi : b.Integral) :
    B.retainedOrder hx = ((L.U.cellOrder ((E.projects.integral_iff b).mpr hi) : ℝ) : WithTop ℝ) := by
  obtain ⟨Y, hy, _⟩ := b.property.1
  rw [retainedOrder_eq hx hb hy, L.U.cellOrder_eq _ (E.projects b Y hy)]

namespace LocalData.LocalFactor
variable {L} {p : ℕ} [Fact p.Prime] [CharP F p]
    {hw : ¬ p ∣ Nat.card D.datum.weylGroup} {hg : ¬ p ∣ Nat.card Γ} {hc : E.HasChamber}
    (W : L.LocalFactor.{u,t,v'} hw hg hc)

def originalOrder : ℕ := W.X.U.cellOrder (((E.localProjects W.f).integral_iff W.b).mpr W.hb)

theorem originalOrder_eq : ((W.originalOrder : ℝ) : WithTop ℝ) =
    algebraicExtensionAddValuation W.K (SeparableClosure W.K) W.Z.rootProduct :=
  W.X.U.cellOrder_eq _ (E.localProjects W.f W.b W.Z W.hz)

theorem originalFactor_sq : W.originalFactor ^ 2 * (residueCardinality W.K : ℝ) ^ W.originalOrder = 1 :=
  W.X.U.halfDensity_sq _

end LocalData.LocalFactor
end RootInduction
end Langlands.Endoscopy.Weighted
