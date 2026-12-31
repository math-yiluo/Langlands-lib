import Langlands.Stabilization.Ordinary.Spectral.OuterInversion
import Langlands.Stabilization.Ordinary.Spectral.ProductSupport

/-! Local spectral columns on an inducing orbital tensor. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 6100

open Finset Langlands.TraceFormula.Ordinary
open Langlands.Stabilization.Local.WeightedCharacters.SemiGlobal
open scoped Classical TensorProduct

namespace Langlands.Stabilization.Ordinary.Spectral

namespace PlaceInverse

def Supported (A : PlaceInverse) (j : A.J) : Prop :=
  ∀ f, (∀ a, A.trace a f = 0) → A.row j f = 0

section Padic
open Langlands.Stabilization.Local.Weighted Langlands.GroupScheme
open Langlands.Endoscopy.SimultaneousTransfer Langlands.HarmonicAnalysis
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

theorem supported_padic {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K] {M : SourceSpace K} {m : ℕ}
    {Q : PadicCharacters M m} {J : Type*} (A : Q.Rows J) {a : Fin m} {c : J →₀ ℂ}
    (h : A.Inverts a c) (j : ↥c.support) : (ofPadic A h).Supported j :=
  A.supported j.val

end Padic
end PlaceInverse

namespace FibreInversion

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  CentralDatum.Level.Measures.haar CentralDatum.Level.secondCountableDomain

universe l

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} {D : L.CharacterData.{0,l}} {M : S.Levi} (P : FibreInversion D M)

abbrev Labels := ∀ v, Fin (P.place v).size

def chosen : P.Labels := fun v => (P.place v).chosen

def productEntry (j : P.Choices) (a : P.Labels) : ℂ := ∏ v, (P.place v).entry (j v) (a v)

/-- A tuple may describe several ordinary classes, or none. -/
def assemble (d : P.Labels → L.Rep M →₀ ℂ) (j : P.Choices) : L.Rep M →₀ ℂ :=
  ∑ a : P.Labels, P.productEntry j a • d a

theorem inverse_entry (a : P.Labels) :
    ∑ j : P.Choices, P.coefficient j * P.productEntry j a =
      if P.chosen = a then 1 else 0 := by
  refine (P.local_inverse (fun v => (P.place v).probe (a v))).trans ?_
  simp only [localTrace, PlaceInverse.trace_probe]
  by_cases h : P.chosen = a
  · subst a
    simp [chosen]
  · have ⟨v,hv⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact prod_eq_zero (mem_univ v) (ite_eq_right hv)

theorem inverse_assemble (d : P.Labels → L.Rep M →₀ ℂ) :
    ∑ j : P.Choices, P.coefficient j • P.assemble d j = d P.chosen := by
  simp only [assemble, Finset.smul_sum, smul_smul]
  rw [sum_comm]
  simp only [← Finset.sum_smul, P.inverse_entry, ite_smul, one_smul, zero_smul]
  simp

theorem assemble_zero (d : P.Labels → L.Rep M →₀ ℂ) (j : P.Choices)
    (h : ∀ a, d a ≠ 0 → ∃ v, (P.place v).entry (j v) (a v) = 0) :
    P.assemble d j = 0 := by
  apply sum_eq_zero
  intro a _
  by_cases hd : d a = 0
  · rw [hd, smul_zero]
  obtain ⟨v,hv⟩ := h a hd
  rw [productEntry, prod_eq_zero (mem_univ v) hv, zero_smul]

variable (j : P.Choices)

abbrev LocalClass (w : (P.branch j).Q.ι) :=
  ((P.branch j).Q.D.localAt w ((P.fibre j).m w)).A.Q

abbrev Cuts := ∀ w, P.LocalClass j w →ₗ[ℂ] (P.place (P.loc j w)).source.Test

abbrev OrbitalTensor := ⨂[ℂ] w, P.LocalClass j w

def column (b : P.Cuts j) (a : P.Labels) : P.OrbitalTensor j →ₗ[ℂ] ℂ :=
  evaluate (fun w => (P.place (P.loc j w)).trace (a (P.loc j w)) ∘ₗ b w)

def stableForm (b : P.Cuts j) : P.OrbitalTensor j →ₗ[ℂ] ℂ :=
  evaluate (fun w => (P.place (P.loc j w)).rowForm (j (P.loc j w)) ∘ₗ b w)

theorem stable_expansion (hz : ∀ v, (P.place v).Supported (j v)) (b : P.Cuts j) :
    P.stableForm j b = ∑ a : P.Labels, P.productEntry j a • P.column j b a := by
  apply PiTensorProduct.ext
  refine MultilinearMap.ext fun q => ?_
  simp only [stableForm, column, LinearMap.compMultilinearMap_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, evaluate_pure, LinearMap.comp_apply]
  let V (v) := Fin (P.place v).size
  let E := (Equiv.piCongrLeft V (P.loc j)).symm
  let v := P.loc j
  let r (w) (a : V (v w)) := (P.place (v w)).entry (j (v w)) a *
    (P.place (v w)).trace a (b w (q w))
  calc
    _ = ∏ w, ∑ a : V (v w), r w a := prod_congr rfl fun w _ =>
      (P.place (v w)).expand _ (hz (v w)) _
    _ = ∑ a : P.Labels, ∏ w, r w (E a w) := by
      rw [Fintype.prod_sum]
      exact (E.sum_comp (fun t => ∏ w, r w (t w))).symm
    _ = _ := by
      refine sum_congr rfl fun a _ => ?_
      rw [productEntry, ← v.prod_comp (fun z => (P.place z).entry (j z) (a z)), ← prod_mul_distrib]
      rfl

end FibreInversion
end Langlands.Stabilization.Ordinary.Spectral

#check Langlands.Stabilization.Ordinary.Spectral.PlaceInverse.Supported
