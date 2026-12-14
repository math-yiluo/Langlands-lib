import Langlands.BaseChange.Unitary.SimilitudeChartAssociatedCentralizers
import Langlands.Analysis.Local.QuotientMeasureEquiv

/-! # Lifting local centralizer conjugations to multiplier charts -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 2000

open Langlands.TraceFormula Langlands.QuotientIntegration
namespace Langlands.BaseChange.Unitary.SimilitudeChartDatum

variable {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H]

section Restriction
variable {P Q : Type*} [Group P] [TopologicalSpace P]
    [Group Q] [TopologicalSpace Q]
    {J : Subgroup P} {U : Subgroup Q}

/-- The centralizer in an equivariant group chart is the intersection with
its ambient centralizer. -/
def centralizerChart (j : G ≃ₜ* J) (θ : G →* G) (τ : P →* P)
    (hj : ∀ t, (j (θ t)).val = τ (j t).val) (z : G) :
    twistedCentralizer θ z ≃ₜ* J.subgroupOf (twistedCentralizer τ (j z).val) := by
  let e := J.subtype.comp j.toMonoidHom
  have hi : Function.Injective e := Subtype.val_injective.comp j.injective
  have hm (t : G) : e t ∈ twistedCentralizer τ (e z) ↔ t ∈ twistedCentralizer θ z := by
    rw [mem_twistedCentralizer, mem_twistedCentralizer, ← hi.eq_iff (a := t⁻¹ * z * θ t),
      map_mul, map_mul, map_inv, show e (θ t) = τ (e t) from hj t]
  exact {
    toFun := fun t => ⟨⟨e t.val, (hm t.val).2 t.property⟩, (j t.val).property⟩
    invFun := fun u => ⟨j.symm ⟨u.val.val,u.property⟩, (hm _).1 (by
      change (j (j.symm _)).val ∈ _
      rw [j.apply_symm_apply]
      exact u.val.property)⟩
    left_inv := fun t => Subtype.ext (j.symm_apply_apply (t.val))
    right_inv := fun u => Subtype.ext (Subtype.ext (congrArg (fun w : J => w.val)
      (j.apply_symm_apply ⟨u.val.val,u.property⟩)))
    map_mul' := fun a b => Subtype.ext (Subtype.ext (map_mul e a.val b.val))
    continuous_toFun := ((continuous_subtype_val.comp (j.continuous.comp
      continuous_subtype_val)).subtype_mk _).subtype_mk _
    continuous_invFun := (j.symm.continuous.comp ((continuous_subtype_val.comp
      continuous_subtype_val).subtype_mk _)).subtype_mk _ }

private theorem lift_equiv (j : G ≃ₜ* J) (u : H ≃ₜ* U) (z : G) (x : H)
    (θ : H →* H) (τ : Q →* Q) (hu : ∀ t, (u (θ t)).val = τ (u t).val)
    (e : twistedCentralizer (MonoidHom.id P) (j z).val ≃ₜ* twistedCentralizer τ (u x).val)
    (he : ∀ t, (e t).val ∈ U ↔ t.val ∈ J) :
    ∃ Ψ : twistedCentralizer (MonoidHom.id G) z ≃ₜ* twistedCentralizer θ x,
    ∀ t, (u (Ψ t).val).val = (e (centralizerChart j (MonoidHom.id G) (MonoidHom.id P)
      (fun _ => rfl) z t).val).val := by
  let a := centralizerChart j (MonoidHom.id G) (MonoidHom.id P) (fun _ => rfl) z
  let b := centralizerChart u θ τ hu x
  let l := subgroupContinuousMulEquiv e (J.subgroupOf _) (U.subgroupOf _) he
  exact ⟨(a.trans l).trans b.symm, fun t => congrArg (fun w => w.val.val)
    (b.apply_symm_apply (l (a t)))⟩
end Restriction

variable {F₀ : Type*} [Field F₀] [CharZero F₀] [TopologicalSpace F₀] [ValuativeRel F₀]
  [IsNonarchimedeanLocalField F₀] {I : Type*}
  {F : I → Type*} [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, Algebra F₀ (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, IsNonarchimedeanLocalField (F i)]
  {n : ℕ} [NeZero n] (R : SimilitudeChartDatum (F₀ := F₀) F n)
  (ρ : ChartMultiplierConstraint)
  (j : G ≃ₜ* R.J₀ ρ) (u : H ≃ₜ* R.Jₑ ρ) (z : G)

local notation "D" => SimilitudeChartDatum.relative R
local notation "γ" => Subtype.val (j z)
local notation "idG" => MonoidHom.id G

theorem lift_ordinary (hz : R.IsRegular γ) (x : G) (hx : j x ∈ R.ordinaryFibre ρ (j z))
    (h : ∀ i, (D i).base.H)
    (hh : ∀ i, MulAut.conj (h i) ((D i).base.matrixUnit (γ i)) = (D i).base.matrixUnit ((j x).val i)) :
    ∃ Ψ : twistedCentralizer idG z ≃ₜ* twistedCentralizer idG x,
    (∀ t, R.ν₀ (j (Ψ t).val).val = R.ν₀ (j t.val).val) ∧
    ∀ t i, (D i).base.matrixUnit ((j (Ψ t).val).val i) =
      MulAut.conj (h i) ((D i).base.matrixUnit ((j t.val).val i)) := by
  let e := (R.centralizerPiEquiv₀ γ).trans ((piContinuousMulEquiv fun i =>
    (D i).base.centralizerConj (hz i) (h i) (hh i) (hx i).1).trans
      (R.centralizerPiEquiv₀ (j x).val).symm)
  obtain ⟨Ψ,hΨ⟩ := lift_equiv j j z x idG (MonoidHom.id _) (fun _ => rfl) e (fun _ => Iff.rfl)
  refine ⟨Ψ, fun t => ?_, fun t i => ?_⟩
  · rw [hΨ]
    rfl
  rw [hΨ]
  rfl

theorem lift_twisted [Nonempty I] (θ : H →* H) (hu : ∀ t, u (θ t) = R.chartTwist ρ (u t))
    (hz : R.IsRegular γ) (x : H) (hx : u x ∈ R.normFibre ρ (j z))
    (h : ∀ i, (D i).upper.H)
    (hh : ∀ i, MulAut.conj (h i) ((D i).upper.matrixUnit ((D i).baseChange (γ i))) =
      (D i).upper.matrixUnit ((D i).norm ((u x).val i))) :
    ∃ Ψ : twistedCentralizer idG z ≃ₜ* twistedCentralizer θ x,
    (∀ t, R.νₑ (u (Ψ t).val).val = R.extendScalars (R.ν₀ (j t.val).val)) ∧
    ∀ t i, (D i).upper.matrixUnit ((u (Ψ t).val).val i) =
      MulAut.conj (h i) ((D i).ambientExtend ((D i).base.matrixUnit ((j t.val).val i))) := by
  let e := (R.centralizerPiEquiv₀ γ).trans ((piContinuousMulEquiv fun i =>
    (D i).twistedCentralizerConj (hz i) (h i) (hh i) (hx i).1).trans
      (R.centralizerPiEquivₑ (u x).val).symm)
  obtain ⟨Ψ,hΨ⟩ := lift_equiv j u z x θ R.action.toMonoidHom
    (fun t => congrArg Subtype.val (hu t)) e
    (fun t => R.extendScalars_mem_Cₑ_iff ρ (R.ν₀ t.val))
  refine ⟨Ψ, fun t => ?_, fun t i => ?_⟩
  · rw [hΨ]
    rfl
  rw [hΨ]
  rfl

end Langlands.BaseChange.Unitary.SimilitudeChartDatum
