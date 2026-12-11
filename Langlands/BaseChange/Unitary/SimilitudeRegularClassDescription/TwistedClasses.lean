import Langlands.BaseChange.Unitary.SimilitudeRegularClassDescription.OrdinaryClasses

/-! # Twisted regular classes and their parameters

Let `θ` be the cyclic generator acting on the upper similitude group and `γ` a regular
semisimple base similitude with matrix `γ̃` over the extension. An element `δ` whose ordered
norm `δ θ(δ) ⋯ θ^{d-1}(δ)` is conjugate to `γ̃` by an ambient unit `h` is presented by the
parameters `a = h* h`, `b = h⁻¹ δ θ(h)` and `c = μ(δ)`: then `N_θ(b) = γ̃`, `b` and `a` lie in
`M[γ̃]`, `b* a b = c θ(a)` and `N(c) = μ(γ)`. Conversely such parameters with `a = h* h` give
`δ = h b θ(h)⁻¹`. Twisted conjugation `δ ↦ p⁻¹ δ θ(p)` changes the parameters by
`t = h⁻¹ p h'` and `s = μ(p)⁻¹`. These are the computations of Labesse, Astérisque 257
(1999), §2.5 (pp. 61–62), for the twisted group. -/

noncomputable section

set_option autoImplicit false

open Langlands.Shimura Langlands.TraceFormula
open scoped BigOperators Matrix

namespace Langlands.BaseChange.Unitary

universe u v r

namespace TwistedClassAlgebra

variable {R : Type*} {A : Type*} [CommRing R] [Ring A] [Algebra R A]
  (σ : AlgebraInvolution R A) (θ : MulAut Aˣ)

/-- The Gram parameter of a twisted frame satisfies `σ(b) a b = c θ(a)`. -/
theorem twisted_gram {δ h : Aˣ} {c : Rˣ}
    (hδ : δ * σ.units δ = AlgebraInvolution.scalarUnits c)
    (hθσ : ∀ x, θ (σ.units x) = σ.units (θ x)) :
    σ.units (h⁻¹ * δ * θ h) * (σ.units h * h) * (h⁻¹ * δ * θ h) =
      AlgebraInvolution.scalarUnits c * θ (σ.units h * h) := by
  set z : Aˣ := AlgebraInvolution.scalarUnits c with hzdef
  have hz : ∀ y : Aˣ, Commute z y := fun y => AlgebraInvolution.scalarUnits_commute c y
  rw [σ.units_mul, σ.units_mul, σ.units_inv, OrdinaryClassAlgebra.units_eq_of_similitude σ hδ,
    map_mul, ← hθσ]
  calc θ (σ.units h) * (δ⁻¹ * z * (σ.units h)⁻¹) * (σ.units h * h) * (h⁻¹ * δ * θ h)
      = θ (σ.units h) * δ⁻¹ * (z * δ) * θ h := by group
    _ = θ (σ.units h) * z * θ h := by
        rw [(hz δ).eq]
        group
    _ = z * (θ (σ.units h) * θ h) := by
        rw [← (hz _).eq, mul_assoc]

/-- Parameters with `σ(b) a b = c θ(a)` and `a = σ(h) h` give the similitude
`h b θ(h)⁻¹` of multiplier `c`. -/
theorem twisted_similitude {h b : Aˣ} {c : Rˣ}
    (hb : σ.units b * (σ.units h * h) * b =
      AlgebraInvolution.scalarUnits c * θ (σ.units h * h))
    (hθσ : ∀ x, θ (σ.units x) = σ.units (θ x)) :
    h * b * (θ h)⁻¹ * σ.units (h * b * (θ h)⁻¹) = AlgebraInvolution.scalarUnits c := by
  set z : Aˣ := AlgebraInvolution.scalarUnits c with hzdef
  have hz : ∀ y : Aˣ, z * y = y * z := fun y => (AlgebraInvolution.scalarUnits_commute c y).eq
  have e : θ (σ.units h) * θ h = z⁻¹ * (σ.units b * (σ.units h * h) * b) := by
    rw [← map_mul, hb, inv_mul_cancel_left]
  rw [σ.units_mul, σ.units_mul, σ.units_inv, ← hθσ]
  calc h * b * (θ h)⁻¹ * ((θ (σ.units h))⁻¹ * (σ.units b * σ.units h))
      = h * b * (θ (σ.units h) * θ h)⁻¹ * σ.units b * σ.units h := by group
    _ = h * b * (z⁻¹ * (σ.units b * (σ.units h * h) * b))⁻¹ * σ.units b * σ.units h := by
        rw [e]
    _ = z := by
        rw [mul_inv_rev, inv_inv]
        simp only [mul_assoc, hz]
        group

/-- The multiplier bookkeeping of a twisted change of frame. -/
theorem inv_inv_mul_map_inv {G : Type*} [CommGroup G] (f : G →* G) (s c : G) :
    s⁻¹⁻¹ * c * f s⁻¹ = c * s / f s := by
  rw [inv_inv, map_inv, div_eq_mul_inv, mul_comm s]

end TwistedClassAlgebra

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (D : UnramifiedSimilitudeDatum F n)

namespace UnramifiedSimilitudeDatum

omit [NeZero n] in
/-- The generator on matrices commutes with the adjoint. -/
theorem adjoint_matrixAction (X : D.upper.unitary.R) :
    D.upper.adjoint (D.matrixAction X) = D.matrixAction (D.upper.adjoint X) :=
  (D.upper.map_adjoint D.upper D.coefficientAction.toRingHom D.coefficientAction_conj X).symm

omit [NeZero n] in
/-- The generator on ambient units commutes with the adjoint. -/
theorem ambientAction_adjoint (x : D.upper.H) :
    D.ambientAction (D.upper.adjoint.units x) = D.upper.adjoint.units (D.ambientAction x) :=
  Units.ext (D.adjoint_matrixAction x.val).symm

/-- The matrix of a base-changed element is fixed by the generator. -/
theorem ambientAction_baseChange (γ : D.base.G) :
    D.ambientAction (D.upper.matrixUnit (D.baseChange γ)) = D.upper.matrixUnit (D.baseChange γ) :=
  congrArg D.upper.matrixUnit (D.action_baseChange γ)

omit [NeZero n] in
/-- The ordered norm of a twisted conjugate under a generator of period `d`. -/
theorem orderedNorm_twistedConj_period (x b : D.upper.H) :
    orderedNorm D.ambientAction D.degree (x⁻¹ * b * D.ambientAction x) =
      x⁻¹ * orderedNorm D.ambientAction D.degree b * x := by
  rw [orderedNorm_twistedConj, D.ambientAction_period]
  rfl

omit [NeZero n] in
/-- An element whose ordered norm is a fixed matrix commutes with it. -/
theorem commute_of_orderedNorm_eq {b g : D.upper.H} (hg : D.ambientAction g = g)
    (hb : orderedNorm D.ambientAction D.degree b = g) : Commute b g := by
  have h := apply_orderedNorm D.ambientAction D.degree b
  rw [hb, hg, D.ambientAction_period] at h
  change g = b⁻¹ * g * b at h
  change b * g = g * b
  calc b * g = b * (b⁻¹ * g * b) := by rw [← h]
    _ = g * b := by group

/-- Every norm of `γ` is presented by twisted class parameters. -/
theorem exists_twistedClassParameter {γ : D.base.G} (hγ : D.base.IsRegularSemisimple γ)
    {δ : D.upper.G} (hδ : D.IsNormOf γ δ) :
    ∃ (a b : D.upper.H) (c : D.extension.Lˣ),
      D.IsTwistedClassParameter γ a b c ∧ D.PresentsTwistedClass δ a b c := by
  have hγL := D.regular_baseChange hγ
  obtain ⟨hμ, h, hh⟩ := hδ
  rw [MulAut.conj_apply, D.norm_matrixUnit] at hh
  have hN : orderedNorm D.ambientAction D.degree
      (h⁻¹ * D.upper.matrixUnit δ * D.ambientAction h) = D.upper.matrixUnit (D.baseChange γ) := by
    rw [D.orderedNorm_twistedConj_period, ← hh]
    group
  have hgram : Commute (D.upper.adjoint.units h * h) (D.upper.matrixUnit (D.baseChange γ)) := by
    apply OrdinaryClassAlgebra.commute_gram_of_conj D.upper.adjoint
      (D.upper.matrixUnit_similitude (D.baseChange γ))
    rw [hh, ← D.norm_matrixUnit, D.upper.matrixUnit_similitude, D.norm_multiplier, ← hμ]
    rfl
  refine ⟨D.upper.frameGram h, h⁻¹ * D.upper.matrixUnit δ * D.ambientAction h,
    D.upper.multiplier δ, ⟨⟨?_, ?_, h, rfl⟩, ?_, hN, ?_, hμ.symm⟩, h, rfl, rfl, rfl⟩
  · exact (D.upper.inRegularAlgebra_iff hγL _).mpr hgram.units_val
  · simp [SimilitudeModel.frameGram]
  · exact (D.upper.inRegularAlgebra_iff hγL _).mpr
      (D.commute_of_orderedNorm_eq (D.ambientAction_baseChange γ) hN).units_val
  · exact TwistedClassAlgebra.twisted_gram D.upper.adjoint D.ambientAction
      (D.upper.matrixUnit_similitude δ) D.ambientAction_adjoint

omit [NeZero n] in
/-- A twisted conjugator between two elements with the same ordered norm commutes with it. -/
theorem commute_of_orderedNorm_twistedConj {b t g : D.upper.H}
    (hN : orderedNorm D.ambientAction D.degree b = g)
    (hN' : orderedNorm D.ambientAction D.degree (t⁻¹ * b * D.ambientAction t) = g) :
    Commute t g := by
  rw [D.orderedNorm_twistedConj_period, hN] at hN'
  change t * g = g * t
  calc t * g = t * (t⁻¹ * g * t) := by rw [hN']
    _ = g * t := by group

/-- The multiplier of a twisted conjugate. -/
theorem multiplier_twistedConj (p δ : D.upper.G) :
    D.upper.multiplier (p⁻¹ * δ * D.action.toMonoidHom p) =
      (D.upper.multiplier p)⁻¹ * D.upper.multiplier δ *
        Units.map D.generator.toRingHom.toMonoidHom (D.upper.multiplier p) := by
  rw [map_mul, map_mul, map_inv]
  rfl

/-- Twisted class parameters are realized by a norm of `γ`. -/
theorem exists_twistedClass {γ : D.base.G} {a b : D.upper.H} {c : D.extension.Lˣ}
    (hp : D.IsTwistedClassParameter γ a b c) :
    ∃ δ : D.upper.G, D.IsNormOf γ δ ∧ D.PresentsTwistedClass δ a b c := by
  obtain ⟨⟨-, -, h, rfl⟩, -, hN, hb, hc⟩ := hp
  refine ⟨D.upper.ofSimilitude (h * b * (D.ambientAction h)⁻¹) c
    (TwistedClassAlgebra.twisted_similitude D.upper.adjoint D.ambientAction hb
      D.ambientAction_adjoint), ⟨hc.symm, h, ?_⟩, h, rfl, ?_, rfl⟩
  · rw [MulAut.conj_apply, D.norm_matrixUnit, SimilitudeModel.matrixUnit_ofSimilitude]
    have := D.orderedNorm_twistedConj_period h⁻¹ b
    rw [inv_inv, map_inv, hN] at this
    exact this.symm
  · rw [SimilitudeModel.matrixUnit_ofSimilitude]
    group

/-- Twisted conjugacy of presented norms is equivalence of their twisted parameters. -/
theorem isTwistedConjugate_iff_isEquivalentTwistedParameter {γ : D.base.G}
    (hγ : D.base.IsRegularSemisimple γ) {δ δ' : D.upper.G} {a b a' b' : D.upper.H}
    {c c' : D.extension.Lˣ} (hp : D.IsTwistedClassParameter γ a b c)
    (hp' : D.IsTwistedClassParameter γ a' b' c') (hδ : D.PresentsTwistedClass δ a b c)
    (hδ' : D.PresentsTwistedClass δ' a' b' c') :
    IsTwistedConjugate ⊤ D.action.toMonoidHom δ δ' ↔
      D.IsEquivalentTwistedParameter γ a b a' b' c c' := by
  have hγL := D.regular_baseChange hγ
  obtain ⟨-, -, hN, -, -⟩ := hp
  obtain ⟨-, -, hN', -, -⟩ := hp'
  obtain ⟨h, rfl, rfl, rfl⟩ := hδ
  obtain ⟨h', rfl, rfl, rfl⟩ := hδ'
  constructor
  · rintro ⟨p, -, hp⟩
    have hpm : (D.upper.matrixUnit p)⁻¹ * D.upper.matrixUnit δ *
        D.ambientAction (D.upper.matrixUnit p) = D.upper.matrixUnit δ' := by
      rw [← D.action_matrixUnit, ← map_inv, ← map_mul, ← map_mul, ← hp]
      rfl
    have hb : h'⁻¹ * D.upper.matrixUnit δ' * D.ambientAction h' =
        (h⁻¹ * D.upper.matrixUnit p * h')⁻¹ * (h⁻¹ * D.upper.matrixUnit δ * D.ambientAction h) *
          D.ambientAction (h⁻¹ * D.upper.matrixUnit p * h') := by
      rw [← hpm]
      simp only [map_mul, map_inv]
      group
    refine ⟨(D.upper.multiplier p)⁻¹, h⁻¹ * D.upper.matrixUnit p * h', ?_,
      OrdinaryClassAlgebra.gram_change D.upper.adjoint (D.upper.matrixUnit_similitude p),
      hb, ?_⟩
    · rw [hb] at hN'
      exact (D.upper.inRegularAlgebra_iff hγL _).mpr
        (D.commute_of_orderedNorm_twistedConj hN hN').units_val
    · rw [← hp, map_mul, map_mul, map_inv, map_inv, div_inv_eq_mul]
      change (D.upper.multiplier p)⁻¹ * D.upper.multiplier δ *
          Units.map D.generator.toRingHom.toMonoidHom (D.upper.multiplier p) = _
      rw [mul_comm (D.upper.multiplier p)⁻¹]
  · rintro ⟨s, t, -, ha, hb, hc⟩
    refine ⟨D.upper.ofSimilitude (h * t * h'⁻¹) s⁻¹
      (OrdinaryClassAlgebra.frame_similitude D.upper.adjoint ha), Subgroup.mem_top _, ?_⟩
    apply D.upper.similitude_ext
    · have hδ' : D.upper.matrixUnit δ' =
          h' * (h'⁻¹ * D.upper.matrixUnit δ' * D.ambientAction h') * (D.ambientAction h')⁻¹ := by
        group
      rw [hδ', hb, map_mul, map_mul, map_inv]
      change (h * t * h'⁻¹)⁻¹ * D.upper.matrixUnit δ * D.ambientAction (h * t * h'⁻¹) = _
      simp only [map_mul, map_inv]
      group
    · rw [D.multiplier_twistedConj, SimilitudeModel.multiplier_ofSimilitude, hc]
      exact TwistedClassAlgebra.inv_inv_mul_map_inv _ s _

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
