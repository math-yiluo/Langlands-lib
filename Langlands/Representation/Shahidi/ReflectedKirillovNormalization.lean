import Langlands.Representation.Shahidi.PairingMeasure
import Langlands.Representation.Shahidi.ReflectedKirillovForms

/-! # Transport of normalized pairings between supercuspidal Kirillov models -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory Whittaker

universe uF uV uW

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (n : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2

local notation "G" => GeneralLinear (n + 1) F.Carrier
local notation "N" => upperUnipotent (n + 1) F.Carrier
local notation "P" => mirabolic n F.Carrier
local notation "Q" => quotientReflection (n + 1) F.Carrier
local notation "q" => reflectedMirabolicMap F n

variable {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]
  (π : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V)
  (σ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) W)
  (ψ : UnitaryAdditiveCharacter F.Carrier)
  (ℓ : glFunctionals ψ n π) (L : glFunctionals ψ n σ)
  (hℓ : ℓ.val ≠ 0) (hL : L.val ≠ 0)
  (hπ : IsSupercuspidal π) (hσ : IsSupercuspidal σ)
  (hirrπ : π.IsIrreducible) (hirrσ : σ.IsIrreducible)

/-- Identify two first-column restrictions by their common compact
Kirillov model, with the specified coefficient functionals. -/
def reflectedKirillovComparison :
    Representation.Equiv (π.comp q) (σ.comp q) :=
  (reflectedKirillovEquiv F n π ψ ℓ hℓ hπ hirrπ).trans
    (reflectedKirillovEquiv F n σ ψ L hL hσ hirrσ).symm

local notation "E" => reflectedKirillovComparison F n π σ ψ ℓ L hℓ hL hπ hσ hirrπ hirrσ

theorem reflectedKirillovComparison_coefficient (v : V) (x : P) :
    L.val (σ (Q x.val) (E v)) = ℓ.val (π (Q x.val) v) := by
  let e := reflectedKirillovEquiv F n σ ψ L hL hσ hirrσ
  have he : e (E v) = reflectedKirillovEquiv F n π ψ ℓ hℓ hπ hirrπ v := by
    change e (e.symm _) = _
    exact e.apply_symm_apply _
  simpa only [e, reflectedKirillovEquiv_eval] using
    congrArg (fun f => mirabolicCompactEval (ψ.scale (-1)) n f x) he

theorem reflectedKirillovComparison_functional (v : V) : L.val (E v) = ℓ.val v := by
  simpa only [Subgroup.coe_one, map_one, Module.End.one_apply] using
    reflectedKirillovComparison_coefficient F n π σ ψ ℓ L hℓ hL hπ hσ hirrπ hirrσ v 1

theorem reflectedKirillovComparison_unipotent (u : N) (v : V) :
    E (π u.val v) = σ u.val (E v) := by
  have hu : ∀ i, u.val.val i 0 = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F.Carrier) i 0 := by
    intro i
    by_cases h : i = 0
    · subst i
      simp
    · rw [Matrix.one_apply_ne h]
      exact UpperUnipotent.entry_eq_zero u (Fin.pos_iff_ne_zero.mpr h)
  have hQ : Q u.val ∈ P := by
    apply (quotientReflection_firstColumn_iff n _).mp
    simpa only [quotientReflection_involutive] using hu
  have he := Representation.IntertwiningMap.isIntertwining _ _ (E).toIntertwiningMap ⟨Q u.val, hQ⟩ v
  change E (π (Q (Q u.val)) v) = σ (Q (Q u.val)) (E v) at he
  simpa only [quotientReflection_involutive] using he

variable [MeasurableSpace (upperUnipotent (n + 1) F.Carrier)]

set_option maxHeartbeats 3200000 in
/-- The common compact model identifies the Hermitian forms exactly when
both are normalized for the same unipotent Haar measure. -/
theorem reflectedKirillovComparison_inner
    (dn : Measure N) (b : InvariantPositiveForm π) (c : InvariantPositiveForm σ)
    (hb : IsWhittakerPairingNormalized ψ n π b ℓ dn)
    (hc : IsWhittakerPairingNormalized ψ n σ c L dn) (v w : V) :
    c.inner (E v) (E w) = b.inner v w := by
  let Forms := InvariantBilinear.forms (π.comp q) ((ConjSpace.rep π).comp q) (fun _ => (1 : ℂ))
  let B := reflectedHermitianForm F n π b
  let D := reflectedHermitianForm F n σ c
  let E' : Representation.Equiv ((ConjSpace.rep π).comp q) ((ConjSpace.rep σ).comp q) :=
    ConjSpace.mapEquiv E
  let C := (InvariantBilinear.equivLeft _ _ (E).symm)
    ((InvariantBilinear.equivRight _ _ E'.symm) D)
  obtain ⟨e⟩ := nonempty_reflectedMirabolicForms_equiv F n π hπ hirrπ ψ ℓ hℓ
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hℓ
  change ℓ.val x ≠ 0 at hx
  have hB : B ≠ 0 := by
    intro h₀
    have he := congrArg (fun f : Forms => f.val x (ConjSpace.equiv V x)) h₀
    change b.inner x x = 0 at he
    exact hx (by rw [b.definite x he, map_zero])
  have hBe : e B ≠ 0 := fun h₀ => hB (e.injective (h₀.trans (map_zero e).symm))
  let a := e C / e B
  have hprop : C = a • B := e.injective (by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hBe])
  have hinner (y z : V) : c.inner (E y) (E z) = a * b.inner y z := by
    have he := congrArg (fun f : Forms => f.val z (ConjSpace.equiv V y)) hprop
    change c.inner ((ConjSpace.equiv W).symm (E' (ConjSpace.equiv V y))) (E z) =
      a * b.inner ((ConjSpace.equiv V).symm (ConjSpace.equiv V y)) z at he
    change c.inner ((ConjSpace.equiv W).symm
      (ConjSpace.equiv W (E ((ConjSpace.equiv V).symm (ConjSpace.equiv V y))))) (E z) = _ at he
    simpa only [LinearEquiv.symm_apply_apply] using he
  have hpt (u : N) : whittakerPairingIntegrand ψ n σ c (E x) (E x) u =
      a * whittakerPairingIntegrand ψ n π b x x u := by
    unfold whittakerPairingIntegrand
    rw [← reflectedKirillovComparison_unipotent F n π σ ψ ℓ L hℓ hL hπ hσ hirrπ hirrσ,
      hinner, mul_assoc]
  have hμ : L.val (E x) * starRingEnd ℂ (L.val (E x)) =
      a * (ℓ.val x * starRingEnd ℂ (ℓ.val x)) := by
    rw [← hc.integral_eq, ← hb.integral_eq, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall hpt)
  rw [reflectedKirillovComparison_functional F n π σ ψ ℓ L hℓ hL hπ hσ hirrπ hirrσ] at hμ
  have ha : a = 1 := by
    have hne : ℓ.val x * starRingEnd ℂ (ℓ.val x) ≠ 0 :=
      mul_ne_zero hx ((map_ne_zero (starRingEnd ℂ)).2 hx)
    exact mul_right_cancel₀ hne (hμ.symm.trans (one_mul _).symm)
  rw [hinner, ha, one_mul]

omit [MeasurableSpace (upperUnipotent (n + 1) F.Carrier)] in
theorem reflectedKirillovComparison_kirillovInclusion (v : V)
    (g : GeneralLinear n F.Carrier) :
    L.val (σ (kirillovInclusion n g) (E v)) = ℓ.val (π (kirillovInclusion n g) v) := by
  have hg : Q (kirillovInclusion n g) ∈ P := by
    apply (quotientReflection_firstColumn_iff n _).mp
    rw [quotientReflection_involutive]
    intro i
    induction i using Fin.succAboveCases (0 : Fin (n + 1)) with
    | x =>
      change (Bruhat.insert 0 g) 0 0 = _
      rw [Bruhat.insert_p_p, Matrix.one_apply_eq]
    | p i =>
      change (Bruhat.insert 0 g) ((0 : Fin (n + 1)).succAbove i) 0 = _
      rw [Bruhat.insert_succAbove_p, Matrix.one_apply_ne (Fin.succAbove_ne _ _)]
  have he := reflectedKirillovComparison_coefficient F n π σ ψ ℓ L hℓ hL hπ hσ hirrπ hirrσ
    v ⟨Q (kirillovInclusion n g), hg⟩
  simpa only [quotientReflection_involutive] using he

variable [MeasurableSpace (KirillovQuotient n F.Carrier)]

include hℓ hL hπ hσ hirrπ hirrσ in
/-- Once a smaller quotient measure gives the Kirillov pairing for one
supercuspidal representation, it gives the pairing for every other one
whose Whittaker pairing is normalized by the same upper unipotent measure. -/
theorem reflectedKirillovComparison_normalized
    (dn : Measure N) (b : InvariantPositiveForm π) (c : InvariantPositiveForm σ)
    (hb : IsWhittakerPairingNormalized ψ n π b ℓ dn)
    (hc : IsWhittakerPairingNormalized ψ n σ c L dn)
    (ν : Measure (KirillovQuotient n F.Carrier))
    (hν : IsKirillovPairingNormalized ψ n π ℓ b ν) :
    IsKirillovPairingNormalized ψ n σ L c ν := by
  intro v w
  obtain ⟨v', rfl⟩ := (E).surjective v
  obtain ⟨w', rfl⟩ := (E).surjective w
  change Integrable (kirillovPairingIntegrand ψ n σ L (E v') (E w')) ν ∧
    (∫ x, kirillovPairingIntegrand ψ n σ L (E v') (E w') x ∂ν) = c.inner (E w') (E v')
  have he : kirillovPairingIntegrand ψ n σ L (E v') (E w') =
      kirillovPairingIntegrand ψ n π ℓ v' w' := by
    funext x
    induction x using Quotient.inductionOn with
    | h g => simp only [kirillovPairingIntegrand_mk,
        reflectedKirillovComparison_kirillovInclusion]
  rw [he, reflectedKirillovComparison_inner F n π σ ψ ℓ L hℓ hL hπ hσ hirrπ hirrσ dn b c hb hc]
  exact hν v' w'

end Langlands.Shahidi
