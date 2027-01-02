import Langlands.Endoscopy.Weighted.SimpleBaseTransfer
import Langlands.Endoscopy.Weighted.DoubleBaseTransfer
import Langlands.Endoscopy.Weighted.OrdinaryPoleUnits
import Langlands.Endoscopy.Weighted.PinnedIntegralCell
import Langlands.Endoscopy.Weighted.OriginCountComparison

/-! # Transfer and nonvanishing at the base Levi for simple discriminants -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Langlands.Ngo
open Nonstandard Langlands.Ngo.Nonstandard GeometricLie RationalLie
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie
universe t v' v a b c w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 14000

namespace RootInduction
variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {D : BasedDatum} {S M : Set D.I}
    {Δ : Type v'} [Group Δ] [Finite Δ] {δ : UnramifiedQuotient F Δ}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {Z : ToralPoint D (SeparableClosure F)}
    {Γ : Type v} [Group Γ] {ρ σ : Γ →* D.datum.Aut} (E : RootInduction ρ σ S M)
    (f : Δ →* Γ) {C : LocalLevi δ (σ.comp f) M} (U : LocalLieFamily C e)
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

/-- In the ramified case the exceptional pair belongs to both Levis. -/
theorem countTransfer_of_one (p : ℕ) [Fact p.Prime] [CharP F p]
    (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (he : InvariantFrame σ e) (h : U.Normalized)
    {B : InducedDatum (ρ.comp f) (S := S) ⟨S, Set.Subset.rfl⟩} (Y : B.AtPlace δ e)
    (b : RegularParameter δ (ρ.comp f) S) (hz : toralOrbit S Z = b.val)
    (hb : b.Integral) (hs : ν (Z.productOn S) = 1) (hm : ν (Z.productOn M) = 1) :
    E.CountTransfer f U h Y b 0 := by
  obtain ⟨i, hi, ht⟩ := E.onePair_of_one p hw hz hb hs hm
  obtain ⟨j, hj, ht'⟩ := B.restrict_onePair E.subset ht hi (E.endoscopic_closed.reflect i hi i hi)
  have hx := E.localProjects f b Z hz
  have hx' := B.restrict.map_rep hz
  have hb₀ := ((E.localImage f b).integral_iff hx).mpr ((b.integral_iff hz).mp hb)
  have hb' := (B.restrict.integral_iff b).mpr hb
  have hr : ∀ i ∈ M, ∀ j ∈ M, D.datum.reflectionPerm i j ∈ M :=
    fun i hi j hj => (E.levi_reflects i hi j).mpr hj
  have hr' : ∀ i ∈ B.T, ∀ j ∈ B.T, B.H.datum.reflectionPerm i j ∈ B.T :=
    fun i _ j _ => (B.roots _).mpr (B.index _).property
  have hw' : ¬ p ∣ Nat.card B.H.datum.weylGroup := fun hp => hw (hp.trans B.quotientChart.weyl_card_dvd)
  have hd : FML.ord F (lieDiscriminant F (U.y (E.localImage f b))) = 1 := by
    simpa only [WithTop.coe_one] using (U.base_ord_iff hx 1).mpr (by simpa using hm)
  have hd' : FML.ord F (lieDiscriminant F (Y.U.y (B.restrict.map b))) = 1 := by
    simpa only [WithTop.coe_one] using (Y.U.base_ord_iff hx' 1).mpr (by
      rw [B.productOn_base]; simpa using hs)
  obtain ⟨N⟩ := C.exists_toralModel h.integral.pinning
  obtain ⟨P⟩ := Y.C.exists_toralModel Y.normalized.integral.pinning
  obtain ⟨a, ho⟩ := U.exists_unramifiedIntegralOrbit_of_one h.integral N hr p hw hx hb₀ ht hd
  obtain ⟨a', ho'⟩ := Y.U.exists_unramifiedIntegralOrbit_of_one Y.normalized.integral P hr'
    p hw' hx' hb' ht' hd'
  obtain ⟨A⟩ := LocalLieFamily.OrdinaryChart.nonempty U (weylUnitCentralizer _ _) _ Z hx
  obtain ⟨H⟩ := LocalLieFamily.OrdinaryChart.nonempty Y.U (weylUnitCentralizer _ _) _ _ hx'
  refine E.countTransfer_of_translates f B A H h he hz (n := 1) (by simpa using hs) N P a a' ho ho' ?_
  ext t
  refine (A.translated_units_iff N h.integral hr p hw hb₀ ht hd a ho.integral t).trans
    (Iff.trans ?_ (((E.inducedChart f B A H).translated_units_iff P Y.normalized.integral
      hr' p hw' hb' ht' hd' a' ho'.integral t).symm))
  refine and_congr ⟨fun hu x => ?_, fun hu x => ?_⟩ ?_
  · rw [E.inducedChart_character]
    exact hu _
  · obtain ⟨y, rfl⟩ := B.restrict.e.surjective x
    have hy := hu y
    rw [E.inducedChart_character] at hy
    exact hy
  · rw [E.inducedChart_character, B.root, hj]
    exact Iff.rfl

end RootInduction

theorem simpleBaseTransfer {K : Type t} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {Δ : Type v'} [Group Δ] [Finite Δ]
    (δ : UnramifiedQuotient K Δ) (p : ℕ) [Fact p.Prime] [CharP K p] :
    SimpleBaseTransferStatement.{t,v',v,a,b,c,w} δ p := by
  intro Γ _ _ D ρ σ S M E f V _ _ _ e C U hw _ _ _ he h B Y b Z hz hb n r hl hs hm
  have hc : (n = 0 ∧ r = 0) ∨ (n = 1 ∧ r = 0) ∨ (n = 0 ∧ r = 1) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact E.countTransfer_of_unit f U p hw h Y b hz hb (by simpa using hm)
  · exact E.countTransfer_of_one f U p hw he h Y b hz hb (by simpa using hs) (by simpa using hm)
  · exact E.countTransfer_of_two f U p hw h Y b hz hb (by simpa using hs) (by norm_num at hm ⊢; exact hm)

end Langlands.Endoscopy.Weighted
