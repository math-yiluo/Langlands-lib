import Langlands.Endoscopy.Weighted.GlobalPlaceWeight
import Langlands.Endoscopy.Weighted.AuxiliaryOrders

/-! # Induced systems in global height units at a decomposition subgroup -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection RationalLie InvariantCut Classical
open scoped ValuativeRel
universe u v w a b c
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 16000

variable {D : BasedDatum.{a,b,c}} {Γ : Type*} [Group Γ] {Δ : Type v} [Group Δ]
  {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I} {R : Node S}
  {H : BasedDatum} {η : Γ →* H.datum.Aut} {T : Set H.I}

/-- Restrict equivariance to the local action, keeping both Weyl groups. -/
def ParameterRestriction.along (A : ParameterRestriction ρ η S T) (f : Δ →* Γ) :
    ParameterRestriction (ρ.comp f) (η.comp f) S T where
  e := A.e
  root := A.root
  forward := A.forward
  backward := A.backward
  action g := A.action (f g)

def InducedDatum.along (B : InducedDatum ρ R) (f : Δ →* Γ) : InducedDatum (ρ.comp f) R where
  H := B.H
  η := B.η.comp f
  T := B.T
  restrict := B.restrict.along f
  index := B.index
  root := B.root
  pairing := B.pairing
  action g := B.action (f g)
  roots := B.roots
  levi := ⟨B.levi.1, fun g => B.levi.2 (f g)⟩

variable [Finite Δ] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Δ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D}

/-- Coarsening the Levi orbit uses only the twist condition at the place. -/
def RootInduction.localImage (E : RootInduction ρ σ S M) (f : Δ →* Γ) :
    RegularParameter π (ρ.comp f) S → RegularParameter π (σ.comp f) M :=
  RegularParameter.project E.subset (fun g => E.levi.2 (f g)) (fun g => E.weight_twist (f g))

theorem RootInduction.localProjects (E : RootInduction ρ σ S M) (f : Δ →* Γ) :
    IsParameterProjection (E.localImage (π := π) f) :=
  fun _ _ hz => toralOrbit_eq_coarseOrbit E.subset hz

/-- The scalar before insertion of the direction length. At a transverse
root this recovers the first moment from the local root Levi value. -/
def LocalLieFamily.rootMoment {τ : Δ →* D.datum.Aut} {C : LocalLevi π τ M}
    (U : LocalLieFamily C e) (hc : C.Integral) (b : RegularParameter π τ M)
    (χ : LeviClasses (U.y b) → ℂ) (i : D.I) : ℂ :=
  U.rootLeviValue hc b χ i / ‖C.invariantCut.corootPoint e i‖

namespace InducedDatum
variable (B : InducedDatum ρ R) (f : Δ →* Γ) (d : ℕ)
  {C : LocalLevi π (B.η.comp f) B.T} (U : LocalLieFamily C (B.frame e))
  (hc : C.Integral) (hd : LeviDirections B.η B.T) (he : InvariantFrame σ e)
  (E : RootInduction ρ σ S M) (h : InvariantCut σ M)
  (b : RegularParameter π (ρ.comp f) S) (χ : LeviClasses (U.y ((B.restrict.along f).map b)) → ℂ)
  {Z : ToralPoint D (SeparableClosure F)} (hz : toralOrbit S Z = b.val)
  {m r : ℂ} {i : D.I}

include hc hz in
theorem globalBlock_of_leviUnit (hr : R.val ∩ M = S) (hu : ToralPoint.UnitOutside F Z M)
    (hm : (U.localBlock ((B.restrict.along f).map b) χ).mass = m) :
    ∃ A : LeviBlock.{w,u,u} (hd.cut.fixedRow hd (B.invariant (he.twist E)) ⊤),
      A.block = U.globalBlock hd.cut f d ((B.restrict.along f).map b) χ ∧ A.ConstantOfMass m := by
  rw [← hm]
  exact U.globalBlock_of_unit hd.cut f d hc hd (B.invariant (he.twist E)) _ χ
    ((B.restrict.along f).map_rep hz) (B.restrict_unit_levi hr hu)

include hz in
theorem globalBlock_of_transverse (ht : ToralPoint.Transverse F Z S i)
    (hm : (U.localBlock ((B.restrict.along f).map b) χ).mass = m)
    (hv : ∀ j, (B.index j).val = i → U.rootMoment hc ((B.restrict.along f).map b) χ j = r) :
    ∃ A : LeviBlock.{w,u,u} (hd.cut.fixedRow hd (B.invariant (he.twist E)) ⊤),
      A.block = U.globalBlock hd.cut f d ((B.restrict.along f).map b) χ ∧
      B.SegmentBlock A i (h.corootPoint e i).val m ((d : ℂ) * r * ‖h.corootPoint e i‖) := by
  by_cases hi : i ∈ R.val
  · obtain ⟨j, hj⟩ := B.index.surjective ⟨i, hi⟩
    have hj' : (B.index j).val = i := congrArg Subtype.val hj
    obtain ⟨A, ha, hs⟩ := U.globalBlock_of_transverse hd.cut f d hc hd (B.invariant (he.twist E))
      _ χ ((B.restrict.along f).map_rep hz) (B.restrict_transverse ht j hj')
    have hvect := B.corootPoint_val h hd.cut he E j
    rw [hj'] at hvect
    refine ⟨A, ha, fun _ => ⟨hd.cut.corootPoint (B.frame e) j, hvect, ?_⟩,
      fun hn => (hn hi).elim⟩
    have hn : ‖hd.cut.corootPoint (B.frame e) j‖ = ‖h.corootPoint e i‖ :=
      congrArg norm hvect
    rw [← hm, ← hv j hj', ← hn]
    exact hs
  obtain ⟨A, ha, hs⟩ := U.globalBlock_of_unit hd.cut f d hc hd (B.invariant (he.twist E))
    _ χ ((B.restrict.along f).map_rep hz) (B.restrict_unit_of_absent ht hi)
  exact ⟨A, ha, fun hh => (hi hh).elim, fun _ => hm ▸ hs⟩

end InducedDatum
end Langlands.Endoscopy.Weighted
