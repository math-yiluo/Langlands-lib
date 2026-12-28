import Langlands.Endoscopy.Global.CoefficientProof
import Langlands.Endoscopy.Global.CentreCoordinatesProof
import Langlands.Stabilization.Coefficient.DeltaProof
import Langlands.Stabilization.Coefficient.KerOneProof
import Langlands.Stabilization.Global.HeckeLinkEvaluation

/-! # The principal class in the ordinary discrete sum -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
open Langlands.Global Langlands.Endoscopy.Global Langlands.Endoscopy.Data
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open Langlands.Stabilization.Coefficient
open Langlands.Stabilization.Ordinary.Spectral DiscreteInduction
open scoped Classical

namespace Langlands.Stabilization.Global.HeckePrincipal
universe w u
variable {F : Type} [Field F] [NumberField F] {S : Setting F}

/-- In ordinary endoscopy the twist fixes the entire neutral component. -/
theorem untwisted (S : Setting F) : componentOrder (kappaG S.L.untwisted) = 1 := by
  have he : kappaG S.L.untwisted = neutral (fixedG S.L.untwisted) := by
    apply inf_eq_left.mpr
    intro z _
    refine Subgroup.mem_centralizer_iff.mpr ?_
    rintro x (rfl : x = S.L.untwisted.twist)
    change 1 * z = z * 1
    rw [one_mul, mul_one]
  rw [he, ← Delta.neutral_relIndex]
  exact Subgroup.relIndex_eq_one.mpr (Delta.neutral_le_neutral le_rfl)

variable {d : S.Datum} (h : d.IsPrincipal)
include h

theorem elliptic : d.datum.IsElliptic := by
  intro z hz
  obtain ⟨hz₁, hz₂⟩ := connectedComponentIn_subset _ _ hz
  refine ⟨d.datum.dual_le hz₁, Subgroup.mem_centralizer_iff.mpr fun x hx => ?_⟩
  have hx' : MonoidHom.inl (ComplexGL S.L.n) S.W x ∈ d.datum.group := by
    rw [show d.datum.group = S.L.untwisted.group from h]
    exact hx
  exact congrArg Prod.fst (hz₂ _ hx').symm

theorem outer : Nat.card d.datum.Out = 1 := by
  change d.datum.outKernel.relIndex d.datum.aut = 1
  apply Subgroup.relIndex_eq_one.mpr
  intro z hz
  apply d.datum.dual_le_outKernel
  rw [Setting.Datum.isPrincipal_iff_dual.mp h]
  exact hz.1

theorem barred : barredCentreOrder d.datum = 1 := by
  apply Subgroup.relIndex_eq_one.mpr
  intro z hz
  exact ⟨d.datum.dual_le hz.1, Subgroup.mem_centralizer_iff.mpr fun x hx =>
    Subgroup.mem_centralizer_iff.mp hz.2 x (show x ∈ d.datum.group by
      rw [show d.datum.group = S.L.untwisted.group from h]; exact hx)⟩

theorem equal_kernels (A : GlobalData F d.datum) : A.H.kernelOrder = A.G.kernelOrder := by
  have hc : centreH d.datum = center S.L.untwisted.toMatrixLGroup := by
    unfold centreH center
    rw [Setting.Datum.isPrincipal_iff_dual.mp h]
    rfl
  obtain ⟨c, _, h'⟩ := d.datum.split
  refine CoefficientProof.kernelOrder_eq A.dense A.H A.G 1 ?_ ?_
    (fun w => ⟨c w, (h' w).1, (h' w).2⟩) ?_
  · intro z hz
    simpa [← hc] using hz
  · intro z hz
    simpa [hc] using hz
  · intro b hb
    simpa using d.datum.le hb

theorem unit (A : GlobalData F d.datum) : arthurCoefficient A = 1 := by
  have hf := (kerOneFacts A.G.ρ A.G.smooth).1
  have hp : 0 < A.G.kernelOrder := Nat.card_pos
  have hk : k A = 1 := by
    rw [k, equal_kernels h A, div_self (by exact_mod_cast hp.ne')]
  rw [arthurCoefficient, untwisted S, hk, barred h, outer h]
  norm_num

omit h in
theorem iota_principal {c : S.Eell} (hp : S.IsEllipticRelevant S.principal)
    (he : c = Setting.ClassesWith.mk S.principal hp) : S.iota c = 1 := by
  obtain ⟨R⟩ := Setting.nonempty_realizedRepresentative centreCoordinates c
  have hR : R.datum.IsPrincipal := Setting.Datum.isPrincipal_iff_equivalent.mpr
    (Quotient.exact (R.class_eq.trans he))
  rw [Setting.iota_eq S.coefficientIndependence R]
  exact unit hR (R.realization.globalData R.property.2 R.centreG R.centreH)

omit h in
theorem iota {c : S.Eell} (hc : IsSelf S c) : S.iota c = 1 := by
  obtain ⟨_, hp, he⟩ := hc
  exact iota_principal hp he

end Langlands.Stabilization.Global.HeckePrincipal

namespace Langlands.Stabilization.Global
open HeckeAuxiliaryRead
universe w u

/-- The unit principal coefficient, including for the principal representative
when it is retained in the proper sum, and the ordinary formula with this
normalization derived. -/
def HeckePrincipalStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F],
    (∀ (S : Setting F), componentOrder (kappaG S.L.untwisted) = 1 ∧
      (∀ d : S.Datum, d.IsPrincipal → d.datum.IsElliptic ∧
        Nat.card d.datum.Out = 1 ∧ barredCentreOrder d.datum = 1 ∧
        ∀ A : GlobalData F d.datum, A.H.kernelOrder = A.G.kernelOrder ∧ arthurCoefficient A = 1) ∧
      (∀ hp : S.IsEllipticRelevant S.principal,
        S.iota (Setting.ClassesWith.mk S.principal hp) = 1) ∧
      ∀ c, IsSelf S c → S.iota c = 1) ∧
    ∀ {Idx : Type u} {A : Diagram.{w,u} F Idx} (D : HeckeDiagram A) (i : Idx)
      (t : ℝ), 0 ≤ t → Conditions D i t →
      ((A.site i).S.G.toMultipleGroup.IsQuasiSplit → (A.site i).S.IsRelevant (A.site i).S.principal) →
      (¬ (A.site i).S.G.toMultipleGroup.IsQuasiSplit → HeckeDiagram.Comparison A i t) →
      ∀ b : ∀ c, Chart (A.link i c).transfer (D.X (A.next i c)),
      (∀ c, Compatible (A.link i c) (b c) (D.C (A.next i c))) →
      ∀ (x : (A.site i).Test) (f : ∀ c, Source (A.link i c)) (g : ∀ c, Target (A.link i c)),
      (∀ c, Represents (A.link i c) x (f c)) →
      (∀ c, IsTransfer (A.link i c).transfer (f c) (g c)) →
      HasSum (fun a => ((A.site i).S.iota a : ℂ) *
        full (fun c => D.residual (A.next i c) t ((b c).read (g c))) (A.residual i t x) a)
        ((A.site i).ordinary t x)

end Langlands.Stabilization.Global
