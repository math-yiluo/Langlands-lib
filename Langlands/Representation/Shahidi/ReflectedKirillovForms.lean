import Langlands.Representation.Classification.ConjugateMultisegmentSocle
import Langlands.Representation.RankinSelberg.ConjugateZetaIntegrals
import Langlands.Representation.Shahidi.EqualRankReflectedKirillov
import Langlands.Representation.Unitary.HermitianDual
import Langlands.Representation.Whittaker.MirabolicCompactTwistedPairingProof

/-! # Invariant forms on the reflected compact Kirillov restriction -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis RankinSelberg Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (n : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2

local notation "G" => GeneralLinear (n + 1) F.Carrier
local notation "P" => mirabolic n F.Carrier

/-- In the actual mirabolic coordinates, act through reflection into
the first-column subgroup. -/
def reflectedMirabolicMap : P →* G :=
  (quotientReflection (n + 1) F.Carrier).toMonoidHom.comp (mirabolic n F.Carrier).subtype

variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (π : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V)

/-- An invariant Hermitian form becomes a bilinear form on the reflected
restriction and its complex conjugate. -/
def reflectedHermitianForm (b : InvariantPositiveForm π) :
    InvariantBilinear.forms (π.comp (reflectedMirabolicMap F n))
      ((ConjSpace.rep π).comp (reflectedMirabolicMap F n)) (fun _ => (1 : ℂ)) := by
  let e := ConjSpace.equiv V
  let B : V →ₗ[ℂ] ConjSpace V →ₗ[ℂ] ℂ :=
    LinearMap.mk₂ ℂ (fun v w => b.inner (e.symm w) v)
      (fun v v' w => (b.rightFunctional (e.symm w)).map_add v v')
      (fun a v w => (b.rightFunctional (e.symm w)).map_smul a v)
      (fun v w w' => by rw [map_add, b.add_left])
      (fun a v w => by
        rw [ConjSpace.smul_def, LinearEquiv.symm_apply_apply, b.smul_left,
          starRingEnd_self_apply, smul_eq_mul])
  refine ⟨B, fun g v w => ?_⟩
  change b.inner (e.symm (ConjSpace.rep π (reflectedMirabolicMap F n g) w))
    (π (reflectedMirabolicMap F n g) v) = 1 * b.inner (e.symm w) v
  rw [ConjSpace.rep_apply, e.symm_apply_apply, b.invariant, one_mul]

@[simp]
theorem reflectedHermitianForm_apply (b : InvariantPositiveForm π) (v w : V) :
    (reflectedHermitianForm F n π b).val v (ConjSpace.equiv V w) = b.inner w v := by
  change b.inner ((ConjSpace.equiv V).symm (ConjSpace.equiv V w)) v = _
  rw [LinearEquiv.symm_apply_apply]

set_option maxHeartbeats 2300000 in
/-- The reflected restriction and its conjugate have a one-dimensional
pairing space for a supercuspidal representation. -/
theorem nonempty_reflectedMirabolicForms_equiv (hπ : IsSupercuspidal π) (hirr : π.IsIrreducible)
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ℓ : glFunctionals ψ n π) (hℓ : ℓ.val ≠ 0) :
    Nonempty (InvariantBilinear.forms (π.comp (reflectedMirabolicMap F n))
      ((ConjSpace.rep π).comp (reflectedMirabolicMap F n)) (fun _ => (1 : ℂ)) ≃ₗ[ℂ] ℂ) := by
  let Ψ := ψ.scale (-1)
  let σ := ConjSpace.rep π
  let L : glFunctionals Ψ n σ :=
    conjFunctional (standardCharacter_scale_neg_one_apply ψ n) ℓ
  have hL : L.val ≠ 0 :=
    (conjFunctional_val_ne_zero_iff (standardCharacter_scale_neg_one_apply ψ n) ℓ).mpr hℓ
  have hσ : IsSupercuspidal σ := isSupercuspidal_conjRep hπ
  have hirrσ : σ.IsIrreducible := by
    have h := (isIrreducible_conjComp_iff π (MonoidHom.id G) Function.surjective_id).mpr hirr
    rwa [MonoidHom.comp_id] at h
  let e₁ := reflectedKirillovEquiv F n π ψ ℓ hℓ hπ hirr
  let e₂ := reflectedKirillovEquiv F n σ Ψ L hL hσ hirrσ
  let ρP : Representation ℂ P V := π.comp (reflectedMirabolicMap F n)
  let σP : Representation ℂ P (ConjSpace V) := σ.comp (reflectedMirabolicMap F n)
  have he₁ : ρP.Equiv (mirabolicCompactInduced Ψ n) := e₁
  have he₂ : σP.Equiv (mirabolicCompactInduced (Ψ.scale (-1)) n) := e₂
  obtain ⟨e⟩ := mirabolicCompactTwistedPairing F T n Ψ 0
  have hzero : (fun a : P => determinantWeight (normalizedAbsoluteValue T) a.val (-(0 : ℂ))) =
      fun _ => (1 : ℂ) := by
    funext a
    simp [determinantWeight]
  rw [hzero] at e
  let c := mirabolicCharacterChangeEquiv Ψ (-1) n
  let m := (InvariantBilinear.equivRight (mirabolicCompactInduced Ψ n) (fun _ => (1 : ℂ)) c).symm
  exact ⟨(InvariantBilinear.equivLeft σP _ he₁).trans
    ((InvariantBilinear.equivRight _ _ he₂).trans (m.trans e))⟩

end Langlands.Shahidi
