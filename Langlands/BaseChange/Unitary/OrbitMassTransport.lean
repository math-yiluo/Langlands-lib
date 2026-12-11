import Langlands.BaseChange.Unitary.SaturatedOrbitMass
import Langlands.BaseChange.Unitary.KottwitzFixedPointTransport

/-! # Equivariant transports of fixed cosets and their orbit mass sums -/

noncomputable section

namespace Langlands.BaseChange.Unitary

open Langlands.TraceFormula MeasureTheory

/-- An equivariant bijection of actions along a group isomorphism. -/
structure ActionTransport (P X Q Y : Type*) [Group P] [Group Q] [MulAction P X]
    [MulAction Q Y] where
  /-- The bijection of the acted-on sets. -/
  e : X ≃ Y
  /-- The isomorphism of the acting groups. -/
  f : P ≃* Q
  smul (p : P) (x : X) : e (p • x) = f p • e x

namespace ActionTransport

variable {P X Q Y R Z : Type*} {_ : Group P} {_ : Group Q} {_ : Group R} {_ : MulAction P X}
  {_ : MulAction Q Y} {_ : MulAction R Z}

/-- The composite of two transports. -/
def trans (T : ActionTransport P X Q Y) (T' : ActionTransport Q Y R Z) :
    ActionTransport P X R Z where
  e := T.e.trans T'.e
  f := T.f.trans T'.f
  smul p x := by simp [T.smul, T'.smul]

/-- The inverse transport. -/
def symm (T : ActionTransport P X Q Y) : ActionTransport Q Y P X where
  e := T.e.symm
  f := T.f.symm
  smul q y := by
    apply T.e.injective
    rw [T.smul]
    simp

/-- The isomorphism of the acting groups, as a function. Its instance arguments are found by
unification, which keeps it cheap to state on concrete groups. -/
def hom (T : ActionTransport P X Q Y) : P → Q := T.f

theorem hom_apply (T : ActionTransport P X Q Y) (p : P) : T.hom p = T.f p := rfl

@[simp] theorem trans_f_apply (T : ActionTransport P X Q Y) (T' : ActionTransport Q Y R Z)
    (p : P) : (T.trans T').f p = T'.f (T.f p) := rfl

@[simp] theorem symm_f_apply (T : ActionTransport P X Q Y) (q : Q) : T.symm.f q = T.f.symm q :=
  rfl

/-- Orbit mass sums agree along a transport carrying the measures. -/
theorem orbitMassSum_eq (T : ActionTransport P X Q Y) [MeasurableSpace P] [MeasurableSpace Q]
    [MeasurableMul Q] (m : Measure P) (m' : Measure Q) [m'.IsMulLeftInvariant]
    [m'.IsMulRightInvariant] (hm : ∀ A : Set Q, m' A = m (T.f ⁻¹' A)) :
    orbitMassSum X m = orbitMassSum Y m' :=
  orbitMassSum_congr m m' T.e T.f T.smul hm

end ActionTransport

section Conj

variable {G : Type*} [Group G] (θ : G →* G) (δ : G) (g : G)

/-- Conjugation by `g` maps the twisted centralizer of `g⁻¹ δ θ(g)` onto that of `δ`. -/
def twistedCentralizerConj :
    twistedCentralizer θ (twistedConj θ g δ) ≃* twistedCentralizer θ δ where
  toFun z := ⟨g * z * g⁻¹, by
    have hz : (z : G)⁻¹ * (g⁻¹ * δ * θ g) * θ z = g⁻¹ * δ * θ g := z.property
    change (g * z * g⁻¹)⁻¹ * δ * θ (g * z * g⁻¹) = δ
    calc (g * z * g⁻¹)⁻¹ * δ * θ (g * z * g⁻¹)
        = g * ((z : G)⁻¹ * (g⁻¹ * δ * θ g) * θ z) * (θ g)⁻¹ := by
          simp only [map_mul, map_inv]; group
      _ = δ := by rw [hz]; group⟩
  invFun z := ⟨g⁻¹ * z * g, by
    have hz : (z : G)⁻¹ * δ * θ z = δ := z.property
    change (g⁻¹ * z * g)⁻¹ * (g⁻¹ * δ * θ g) * θ (g⁻¹ * z * g) = g⁻¹ * δ * θ g
    calc (g⁻¹ * z * g)⁻¹ * (g⁻¹ * δ * θ g) * θ (g⁻¹ * z * g)
        = g⁻¹ * ((z : G)⁻¹ * δ * θ z) * θ g := by
          simp only [map_mul, map_inv]; group
      _ = g⁻¹ * δ * θ g := by rw [hz]⟩
  left_inv z := Subtype.ext (by simp [mul_assoc])
  right_inv z := Subtype.ext (by simp [mul_assoc])
  map_mul' z z' := Subtype.ext (by
    change g * ((z : G) * z') * g⁻¹ = (g * z * g⁻¹) * (g * z' * g⁻¹)
    group)

@[simp] theorem twistedCentralizerConj_apply (z : twistedCentralizer θ (twistedConj θ g δ)) :
    (twistedCentralizerConj θ δ g z : G) = g * z * g⁻¹ := rfl

/-- Translation by `g` of the saturated cosets of a twisted conjugate. -/
def saturatedConjTransport (K : Subgroup G) (S : Set G) :
    ActionTransport (twistedCentralizer θ (twistedConj θ g δ))
      (saturatedFixedCosets θ (twistedConj θ g δ) K S)
      (twistedCentralizer θ δ) (saturatedFixedCosets θ δ K S) where
  e :=
    { toFun q := ⟨g • (q : G ⧸ K), by
        obtain ⟨x, hx, hxS⟩ := q.property
        refine ⟨g * x, ?_, ?_⟩
        · rw [← hx]; rfl
        · rw [← twistedConj_mul]; exact hxS⟩
      invFun q := ⟨g⁻¹ • (q : G ⧸ K), by
        obtain ⟨x, hx, hxS⟩ := q.property
        refine ⟨g⁻¹ * x, ?_, ?_⟩
        · rw [← hx]; rfl
        · rw [twistedConj_mul, mul_inv_cancel_left]; exact hxS⟩
      left_inv q := Subtype.ext (inv_smul_smul g _)
      right_inv q := Subtype.ext (smul_inv_smul g _) }
  f := twistedCentralizerConj θ δ g
  smul z q := by
    apply Subtype.ext
    change g • ((z : G) • (q : G ⧸ K)) = ((g * z * g⁻¹ : G)) • (g • (q : G ⧸ K))
    rw [smul_smul, smul_smul, inv_mul_cancel_right]

end Conj

section Iso

variable {H H' : Type*} [Group H] [Group H'] (φ : H ≃* H') {θ : H →* H} {θ' : H' →* H'}
  (hφθ : ∀ z, φ (θ z) = θ' (φ z)) {K : Subgroup H} {K' : Subgroup H'}
  (hK : ∀ z, φ z ∈ K' ↔ z ∈ K) {δ : H} {δ' : H'} (hδ : φ δ = δ')

include hK in
private theorem quotient_rel_iff (x y : H) :
    QuotientGroup.leftRel K' (φ x) (φ y) ↔ QuotientGroup.leftRel K x y := by
  rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, ← map_inv, ← map_mul, hK]

include hK in
/-- An isomorphism carrying `K` to `K'` identifies the left coset spaces. -/
def quotientMulEquiv : H ⧸ K ≃ H' ⧸ K' where
  toFun := Quotient.map' φ fun x y h => (quotient_rel_iff φ hK x y).mpr h
  invFun := Quotient.map' φ.symm fun x y h => by
    rw [← quotient_rel_iff φ hK, φ.apply_symm_apply, φ.apply_symm_apply]
    exact h
  left_inv q := by
    induction q using QuotientGroup.induction_on with
    | H x => exact congrArg QuotientGroup.mk (φ.symm_apply_apply x)
  right_inv q := by
    induction q using QuotientGroup.induction_on with
    | H x => exact congrArg QuotientGroup.mk (φ.apply_symm_apply x)

theorem quotientMulEquiv_mk (x : H) :
    quotientMulEquiv φ hK (QuotientGroup.mk x) = QuotientGroup.mk (φ x) := rfl

theorem quotientMulEquiv_symm_mk (x : H') :
    (quotientMulEquiv φ hK).symm (QuotientGroup.mk x) = QuotientGroup.mk (φ.symm x) := rfl

include hφθ hδ in
private theorem twistedConj_map (x : H) :
    twistedConj θ' (φ x) δ' = φ (twistedConj θ x δ) := by
  simp only [twistedConj_apply, map_mul, map_inv, hφθ, hδ]

/-- An isomorphism intertwining the twists maps the twisted centralizers. -/
def twistedCentralizerMulEquiv : twistedCentralizer θ δ ≃* twistedCentralizer θ' δ' where
  toFun z := ⟨φ z, by
    change twistedConj θ' (φ z) δ' = δ'
    rw [twistedConj_map φ hφθ hδ]
    exact (congrArg φ z.property).trans hδ⟩
  invFun z := ⟨φ.symm z, by
    change twistedConj θ (φ.symm z) δ = δ
    apply φ.injective
    rw [← twistedConj_map φ hφθ hδ, φ.apply_symm_apply, hδ]
    exact z.property⟩
  left_inv z := Subtype.ext (φ.symm_apply_apply _)
  right_inv z := Subtype.ext (φ.apply_symm_apply _)
  map_mul' z z' := Subtype.ext (map_mul φ _ _)

@[simp] theorem twistedCentralizerMulEquiv_apply (z : twistedCentralizer θ δ) :
    (twistedCentralizerMulEquiv φ hφθ hδ z : H') = φ z := rfl

/-- An isomorphism intertwining the twists and the levels transports the fixed cosets. -/
def fixedCosetsMulEquivTransport :
    ActionTransport (twistedCentralizer θ δ) (twistedFixedCosets θ δ K)
      (twistedCentralizer θ' δ') (twistedFixedCosets θ' δ' K') where
  e :=
    { toFun q := ⟨quotientMulEquiv φ hK q, by
        obtain ⟨x, hx, hxK⟩ := q.property
        refine ⟨φ x, ?_, ?_⟩
        · rw [← hx]; rfl
        · rw [twistedConj_map φ hφθ hδ, hK]; exact hxK⟩
      invFun q := ⟨(quotientMulEquiv φ hK).symm q, by
        obtain ⟨x, hx, hxK⟩ := q.property
        refine ⟨φ.symm x, ?_, ?_⟩
        · rw [← hx]; rfl
        · rw [← hK, ← twistedConj_map φ hφθ hδ, φ.apply_symm_apply]; exact hxK⟩
      left_inv q := Subtype.ext ((quotientMulEquiv φ hK).symm_apply_apply _)
      right_inv q := Subtype.ext ((quotientMulEquiv φ hK).apply_symm_apply _) }
  f := twistedCentralizerMulEquiv φ hφθ hδ
  smul z q := by
    apply Subtype.ext
    obtain ⟨q, hq⟩ := q
    induction q using QuotientGroup.induction_on with
    | H x =>
      change quotientMulEquiv φ hK (QuotientGroup.mk ((z : H) * x)) =
        QuotientGroup.mk (φ z * φ x)
      rw [quotientMulEquiv_mk, map_mul]

end Iso

section Levi

variable {G : Type*} [Group G] {θ : G →* G} {K M : Subgroup G} {t : G}
  (hθM : ∀ z ∈ M, θ z ∈ M) (ht : ∀ z ∈ M, θ z * t = t * θ z)
  (hL : LeviDescent θ K M t) (m₀ : M) (hm₀ : (m₀ : G) ∈ K)

/-- Labesse's descent packaged as a transport from the Levi to the elementary set. -/
def leviTransport :
    ActionTransport (twistedCentralizer (leviTwist hθM) m₀)
      (twistedFixedCosets (leviTwist hθM) m₀ (K.comap M.subtype))
      (twistedCentralizer θ ((m₀ : G) * t))
      (saturatedFixedCosets θ ((m₀ : G) * t) K (elementarySet θ K M t)) where
  e := leviCosetEquiv hθM ht hL m₀ hm₀
  f := leviCentralizerEquiv hθM ht hL m₀ hm₀
  smul := leviCosetEquiv_smul hθM ht hL m₀ hm₀

@[simp] theorem leviTransport_f_apply (z : twistedCentralizer (leviTwist hθM) m₀) :
    ((leviTransport hθM ht hL m₀ hm₀).f z : G) = ((z : M) : G) := rfl

end Levi

namespace KottwitzLevel

variable {A : Type*} [Group A] (D : KottwitzLevel A) (t : KottwitzTwist D.l)

/-- Kottwitz's fixed-point transport for a witness, as a transport of actions. -/
theorem exists_actionTransport {γ : D.G} {δ : D.GE} {c : A} (hc : D.correspondsThrough t γ δ c) :
    ∃ T : ActionTransport (D.ordinaryCentralizer γ) (D.ordinaryFixedCosets γ)
      (D.centralizer t δ) (D.twistedCosets t δ),
      ∀ h, ((T.f h : D.GE) : A) = c * ((h : D.G) : A) * c⁻¹ := by
  obtain ⟨e, f, -, hf, he⟩ := D.fixedPointTransport_of_corresponds t hc
  exact ⟨⟨e, f, he⟩, hf⟩

end KottwitzLevel

end Langlands.BaseChange.Unitary
