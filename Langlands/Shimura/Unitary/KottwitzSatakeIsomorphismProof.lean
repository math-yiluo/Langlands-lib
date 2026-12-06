import Langlands.Shimura.Unitary.KottwitzSatakeExtensionCartan
import Langlands.Shimura.Unitary.KottwitzSatakeWeylInvariance

/-! # The Satake isomorphism at the hyperspecial levels -/

open NumberField
open scoped TensorProduct

set_option autoImplicit false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Weil.Local

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]

variable (σ : SecondKindInvolution E K A) (n : ℕ)
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} (hΦ : IsCMSection E K Φ)

private local instance {p : ℕ} [Fact p.Prime] (L : PadicField.{uU} p) : CharZero L.Carrier :=
  Algebra.charZero_of_charZero ℚ_[p] L.Carrier

attribute [local instance] extensionAlgebraInst extensionScalarTowerInst

set_option maxHeartbeats 600000 in
/-- The normalized Satake transform at the base and Frobenius-extension levels
is an injective unital ring map onto the relative-Weyl-invariant rational image. -/
theorem satakeIsomorphism : SatakeIsomorphismStatement.{u, v, w, uU} σ n hΦ := by
  intro hn p hp hunr c θ C
  have : Module.Finite ℚ A := by
    let : Fintype (K →+* ℂ) := Fintype.ofFinite _
    have : Module.Finite (PadicAlgCl p) (PadicAlgCl p ⊗[ℚ] A) :=
      Module.Finite.of_surjective C.coordinates.symm.toLinearEquiv.toLinearMap
        C.coordinates.symm.surjective
    exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat (PadicAlgCl p)
  obtain ⟨charts, conj, conjInteger, involutionEq⟩ := c
  obtain ⟨placeEmbedding, restricts, integers, coordinates, extendsChart⟩ := C
  let τ := σ.involution.linear.toAddHom
  have hOne : τ 1 = 1 := σ.involution.map_one
  have hMul (x y : A) : τ (x * y) = τ y * τ x := σ.involution.map_mul x y
  have hInvolutive : Function.Involutive τ := σ.involution.involutive
  have hCenter (x : K) : τ (algebraMap K A x) = algebraMap K A (cmConjugation E K x) :=
    σ.onCenter x
  let : Algebra E A := Algebra.compHom A (algebraMap E K)
  let : IsScalarTower E K A := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower ℚ E A := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  -- The action through K supplies the scalar tower for the Cartan and orbital arguments.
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
  · rintro ⟨exponent, spec⟩
    let I' : IwasawaExponents (σ := σ') (c := c') (θ := θ) (S := BaseField p)
        hΦ C' (baseEmbedding p) c'.level := ⟨exponent, spec⟩
    have h := isSatakeIsomorphism_of_cartanDatum (I := I') 1 (baseGeometricCartanDatum hn hunr I') rfl
      (satakeTransform_base_mem_rationalSatakeImage hn hunr I')
    unfold IsSatakeIsomorphism at h ⊢
    delta satakeTransform at h ⊢
    exact h
  · rintro r X ⟨exponent, spec⟩
    let e := X.embedding.restrictScalars ℚ
    let I' : IwasawaExponents (σ := σ') (c := c') (θ := θ) (S := X.field.Carrier)
        hΦ C' e (integralLevel C' e) := ⟨exponent, spec⟩
    have h := isSatakeIsomorphism_of_cartanDatum (I := I') r (extensionCartanDatum hn hunr X I') rfl
      (satakeTransform_extension_mem_rationalSatakeImage hn hunr X I')
    unfold IsSatakeIsomorphism at h ⊢
    delta satakeTransform at h ⊢
    exact h

end Langlands.Shimura.KottwitzLocal
