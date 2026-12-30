import Langlands.Endoscopy.Classification.SwapPrincipal
import Langlands.Endoscopy.Classification.ResidualLeviOrbits
import Langlands.Endoscopy.Classification.PrincipalCycle

/-! # Linear forms of the principal orbital equations -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open HarmonicAnalysis MeasureTheory SimultaneousTransfer PrincipalCuts
set_option autoImplicit false
set_option maxHeartbeats 1000000
universe u v w i g r o a

namespace PrincipalCuts
variable {A H : LocalGroup.{g}} {θ : MulAut A.X}

namespace Orbit
variable (p : Orbit A θ)

abbrev integrand (f : SchwartzBruhat A.X) :=
  weightedOrbit (TwistedSpace.ofAut θ) p.point le_rfl 1 f

theorem integrand_rep (f : SchwartzBruhat A.X) (x : A.X) :
    p.integrand f (Quotient.mk _ x) = f (x⁻¹ * p.point * θ x) := by
  have h : (TwistedSpace.ofAut θ).centralizer p.point ≤ (1 : A.X →* ℂˣ).ker := fun _ _ ↦ rfl
  rw [integrand, weightedOrbit, dite_eq_left h]
  exact one_mul _

/-- The discriminant-normalized integral with its specified quotient measure. -/
def form : Distribution A.X where
  toFun := p.value
  map_add' f h := by
    let _ := p.second
    have ha : p.integrand (f + h) = p.integrand f + p.integrand h := by
      funext q
      obtain ⟨x,rfl⟩ := Quotient.exists_rep q
      rw [Pi.add_apply, integrand_rep, integrand_rep, integrand_rep]
      rfl
    unfold value orbital
    rw [show weightedOrbit _ _ _ _ (⇑(f + h)) = _ from ha, Pi.add_def,
      integral_add (p.integrable f) (p.integrable h), mul_add]
  map_smul' c f := by
    let _ := p.second
    have hs : p.integrand (c • f) = fun q ↦ c * p.integrand f q := by
      funext q
      obtain ⟨x,rfl⟩ := Quotient.exists_rep q
      rw [integrand_rep, integrand_rep]
      rfl
    unfold value orbital
    rw [show weightedOrbit _ _ _ _ (⇑(c • f)) = _ from hs, integral_const_mul]
    exact mul_left_comm _ _ _

end Orbit

namespace Row
variable (R : Row A H θ)

def glForm : Distribution A.X := ∑ p ∈ R.source, (R.factor p : ℂ) • p.form

def stableForm : Distribution H.X := ∑ p ∈ R.target, p.form

theorem glForm_apply (f : SchwartzBruhat A.X) :
    R.glForm f = ∑ p ∈ R.source, (R.factor p : ℂ) * p.value f := by
  simp only [glForm, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rfl

theorem matches_iff (f : SchwartzBruhat A.X) (h : SchwartzBruhat H.X) :
    R.Matches f h ↔ R.glForm f = R.stableForm h := by
  rw [glForm_apply, stableForm, LinearMap.sum_apply, eq_comm]
  rfl

end Row
end PrincipalCuts

namespace PacketTable.Transfers
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}}

/-- Vanishing of the twisted character on the kernel of the principal transfer. -/
def PrincipalKernel (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K) : Prop :=
  ∀ f, (D.L x).matching (D.L x).principal f ⟨0, fun _ _ ↦ rfl⟩ → (D.gl x).character f = 0

theorem PresentsRows.kernel_iff {rows : D.PrincipalRows x} (h : D.PresentsRows x rows) :
    D.PrincipalKernel x ↔ Detected (fun R : rows ↦ R.val.glForm) (D.gl x).character := by
  have he (f : SchwartzBruhat (D.gl x).glGroup.X) :
      (D.L x).matching (D.L x).principal f ⟨0, fun _ _ ↦ rfl⟩ ↔
        ∀ R : rows, R.val.glForm f = 0 := by
    refine (h f ⟨0, fun _ _ ↦ rfl⟩).trans ?_
    simp only [Row.matches_iff, map_zero, Subtype.forall]
  exact forall_congr' fun f ↦ imp_congr_left (he f)

end PacketTable.Transfers
end Langlands.Endoscopy.Classification
