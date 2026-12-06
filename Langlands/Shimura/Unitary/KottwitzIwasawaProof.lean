import Langlands.Shimura.Unitary.KottwitzIwasawaCompact
import Langlands.Shimura.Unitary.KottwitzSatakeInputStatements

/-! # Iwasawa exponents at the hyperspecial levels of a unitary similitude chart -/

noncomputable section

open NumberField IsDedekindDomain Langlands Langlands.Weil.Local
open scoped Classical

set_option autoImplicit false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]

section Coefficients

variable [IsScalarTower E K A]
variable {Φ : (E →+* ℝ) → (K →+* ℂ)}
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {S : Type uU} [Field S] [Algebra ℚ S] [Algebra ℚ_[p] S] [IsScalarTower ℚ ℚ_[p] S]
variable [FiniteDimensional ℚ_[p] S]

private theorem exists_iwasawaExponents_of_inertia (hΦ : IsCMSection E K Φ)
    (C : GeometricChart c θ) (e : S →ₐ[ℚ_[p]] PadicAlgCl p) (hn : 0 < n)
    (hunr : IsUnramifiedAt (rationalPrimePlace p) K)
    (he : ∀ (γ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p),
      γ ∈ (PadicField.rational p).absoluteInertia (PadicField.rational p).canonicalTopologicalData →
      ∀ s, γ (e s) = e s) :
    Nonempty (IwasawaExponents hΦ C (e.restrictScalars ℚ)
      (integralLevel C (e.restrictScalars ℚ))) := by
  let eQ := e.restrictScalars ℚ
  let G := σ.rationalInvolution.Points S
  let J := integralLevel C eQ
  have hex (q : G ⧸ J) : ∃ a, IsIwasawaExponent hΦ C eQ J q a := by
    induction q using Quotient.inductionOn with
    | h g =>
      obtain ⟨k, hk, hb⟩ := exists_mul_mem_upperTriangularPoints C e hn g
      let b := g * k
      let m := AlgebraInvolution.Points.multiplier σ.rationalInvolution S b
      let i₀ : K →+* ℂ := Classical.choice (show Nonempty (K →+* ℂ) from inferInstance)
      have hm := exists_prime_zpow_norm_of_mem_iwasawaLabelField C hn e hunr he i₀
        (mem_iwasawaLabelField_coeff C hn e i₀ (m : S)) ((map_ne_zero e).mpr (Units.ne_zero m))
      have hd (i : K →+* ℂ) (k : Fin n) :=
        exists_prime_zpow_norm_of_mem_iwasawaLabelField C hn e hunr he i
          (coordinatesOver_mem_iwasawaLabelField C hn e b.1.1 i k k)
          (pointMatrices_diag_ne_zero C eQ hb i k)
      obtain ⟨a, ha⟩ := exists_isIwasawaExponent_of_upperTriangular C hΦ e hn hb hm hd
      refine ⟨a, ?_⟩
      change IsIwasawaExponent hΦ C eQ J (QuotientGroup.mk g) a
      rw [← QuotientGroup.mk_mul_of_mem g hk]
      exact ha
  refine ⟨⟨fun q => (hex q).choose, fun q a => ⟨?_, ?_⟩⟩⟩
  · intro h
    exact h ▸ (hex q).choose_spec
  · intro ha
    exact isIwasawaExponent_unique C eQ hΦ hn (hex q).choose_spec ha

end Coefficients

variable (σ : SecondKindInvolution E K A) (n : ℕ)
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} (hΦ : IsCMSection E K Φ)

/-- Iwasawa exponents exist for the base chart and for every unramified Frobenius extension. -/
theorem iwasawaExponentsExistence : IwasawaExponentsExistenceStatement.{u, v, w, uU} σ n hΦ := by
  intro hn p hp hunr c θ C
  obtain ⟨charts, conj, conjInteger, involutionEq⟩ := c
  obtain ⟨placeEmbedding, restricts, integers, coordinates, extendsChart⟩ := C
  let originalAlgebra : Algebra E A := inferInstance
  let originalTower : IsScalarTower ℚ E A := inferInstance
  let τ := σ.involution.linear.toAddHom
  have hOne : τ 1 = 1 := σ.involution.map_one
  have hMul (x y : A) : τ (x * y) = τ y * τ x := σ.involution.map_mul x y
  have hInvolutive : Function.Involutive τ := σ.involution.involutive
  have hCenter (x : K) : τ (algebraMap K A x) = algebraMap K A (cmConjugation E K x) :=
    σ.onCenter x
  let : Algebra E A := Algebra.compHom A (algebraMap E K)
  let : IsScalarTower E K A := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower ℚ E A := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  -- The action through `K` makes the scalar tower available while keeping the rational involution.
  let σ' : SecondKindInvolution E K A :=
    { involution :=
        { linear :=
            { toFun := τ
              map_add' := τ.map_add
              map_smul' := fun r x => by
                change τ (r • x) = r • τ x
                rw [Algebra.smul_def, Algebra.smul_def, hMul]
                change τ x * τ (algebraMap K A (algebraMap E K r)) =
                  algebraMap K A (algebraMap E K r) * τ x
                rw [hCenter, (cmConjugation E K).commutes]
                exact (Algebra.commutes _ _).symm }
          map_one := hOne
          map_mul := hMul
          involutive := hInvolutive }
      onCenter := hCenter }
  let c' : UnramifiedChart σ' (rationalPrimePlace p) n :=
    ⟨charts, conj, conjInteger, involutionEq⟩
  let C' : GeometricChart c' θ :=
    ⟨placeEmbedding, restricts, integers, coordinates, extendsChart⟩
  constructor
  · let g : ℚ_[p] →+* BaseField p := (baseFieldEquiv p).symm.toRingEquiv.toRingHom
    let : Algebra ℚ_[p] (BaseField p) := g.toAlgebra
    let : IsScalarTower ℚ ℚ_[p] (BaseField p) := IsScalarTower.of_algebraMap_eq'
      (RingHom.ext_rat _ _)
    let : FiniteDimensional ℚ_[p] (BaseField p) :=
      Module.Finite.of_surjective (Algebra.linearMap ℚ_[p] (BaseField p))
        (baseFieldEquiv p).symm.surjective
    let e : BaseField p →ₐ[ℚ_[p]] PadicAlgCl p :=
      { toRingHom := (baseEmbedding p).toRingHom
        commutes' := fun x => by
          change algebraMap ℚ_[p] (PadicAlgCl p) ((baseFieldEquiv p) ((baseFieldEquiv p).symm x)) = _
          rw [AlgEquiv.apply_symm_apply] }
    have h := exists_iwasawaExponents_of_inertia hΦ C' e hn hunr fun γ _ x =>
      γ.commutes (baseFieldEquiv p x)
    have he : e.restrictScalars ℚ = baseEmbedding p := AlgHom.ext fun _ => rfl
    rw [he, integralLevel_base] at h
    obtain ⟨⟨exponent, spec⟩⟩ := h
    let : Algebra E A := originalAlgebra
    let : IsScalarTower ℚ E A := originalTower
    exact ⟨⟨exponent, spec⟩⟩
  · intro r X
    let : CharZero X.field.Carrier := Algebra.charZero_of_charZero (Padic p) X.field.Carrier
    have hunrX : X.field.canonicalTopologicalData.ramificationIndex = 1 :=
      (LocalClassField.FiniteArtinSystemExistence.ramificationIndex_eq_canonical
        X.field X.localData).symm.trans X.unramified
    obtain ⟨⟨exponent, spec⟩⟩ := exists_iwasawaExponents_of_inertia hΦ C' X.embedding hn hunr
      (inertia_fixes_image_of_unramified X.field X.embedding hunrX)
    let : Algebra E A := originalAlgebra
    let : IsScalarTower ℚ E A := originalTower
    exact ⟨⟨exponent, spec⟩⟩

end Langlands.Shimura.KottwitzLocal
