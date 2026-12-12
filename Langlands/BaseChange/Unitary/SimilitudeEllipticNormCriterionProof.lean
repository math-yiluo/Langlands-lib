import Langlands.BaseChange.Unitary.SimilitudeEllipticNormCriterion.AntidiagonalHermitian
import Langlands.BaseChange.Unitary.SimilitudeEllipticNormCriterion.InitialSimilitude
import Langlands.BaseChange.Unitary.SimilitudeEllipticNormCriterion.SplitElliptic

/-! # The elliptic norm criterion for unramified unitary similitudes -/

noncomputable section

set_option autoImplicit false

open Additive Langlands.ClassFieldTheory.Local Langlands.LocalClassField
open scoped IsMulCommutative TensorProduct

namespace Langlands.BaseChange.Unitary

universe u v z w a b r

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n)

namespace UnramifiedSimilitudeDatum

attribute [local instance] baseCoefficientAlgebra

private def regularElementUnit {γ : D.base.G} (hγ : D.base.IsRegularSemisimple γ) :
    (D.base.regularAlgebra γ)ˣ := by
  let m := D.base.linearMatrix γ
  have hm : Commute m.inv m.val := by
    change m.inv * m.val = m.val * m.inv
    rw [m.inv_val, m.val_inv]
  exact
    { val := D.regularElement γ
      inv := ⟨m.inv, (D.base.mem_regularAlgebra_iff hγ _).mpr hm⟩
      val_inv := Subtype.ext m.val_inv
      inv_val := Subtype.ext m.inv_val }

omit [NeZero n] in
private theorem regularElement_mul_adjoint {γ : D.base.G} (hγ : D.base.IsRegularSemisimple γ) :
    D.regularElement γ * D.regularAdjointAlgEquiv hγ (D.regularElement γ) =
      algebraMap F (D.base.regularAlgebra γ) (D.base.multiplier γ : F) := by
  apply Subtype.ext
  apply D.base.unitary.matrixCoordinates.injective
  change D.base.unitary.matrixCoordinates ((D.regularElement γ).val *
    (D.base.regularAdjoint hγ (D.regularElement γ)).val) = D.base.scalarMatrix (D.base.multiplier γ)
  rw [map_mul, D.base.regularAdjoint_val]
  have h : D.base.unitary.matrixCoordinates (D.regularElement γ).val = (D.base.matrixUnit γ).val :=
    D.base.unitary.matrixCoordinates.apply_symm_apply _
  rw [h, D.base.matrixUnit_mul_adjoint]

/-- In the field case, a cocentre norm supplies a multiplier norm. Ellipticity lets
the norm correction take place on the fixed factors of the regular algebra. -/
private theorem exists_isNormOf_of_isCocentreNorm_field {γ : D.base.G}
    (hM : IsField D.base.M) (hγ : D.base.IsRegularSemisimple γ) (hell : D.base.IsElliptic γ)
    (h : D.IsCocentreNorm (D.base.cocentreProjection γ)) :
    ∃ δ : D.upper.G, D.IsNormOf γ δ := by
  classical
  let : Field D.base.M := hM.toField
  let : Fact (IsField D.base.M) := ⟨hM⟩
  let A := D.base.regularAlgebra γ
  let E := D.base.M
  let L := D.extension.L
  let ν := D.base.multiplier γ
  let τ := D.regularAdjointAlgEquiv hγ
  let : Module.Finite F E := D.baseConj_cyclic.1
  let : IsAbelianGalois F E := D.baseConj_cyclic.isAbelianGalois
  let : Module.Finite F A := Module.Finite.trans E A
  let : IsReduced A := D.base.regularAlgebra_isReduced hγ
  let ι : E →ₐ[F] A := IsScalarTower.toAlgHom F E A
  have hι (e : E) : τ (ι e) = ι (D.baseConj e) :=
    D.base.regularAdjoint_algebraMap hγ e
  have hτ (x : A) : τ (τ x) = x := D.base.regularAdjoint_involutive hγ x
  have hmax (I : Ideal A) (hI : I.IsMaximal) (x : A) (hx : x ∈ I) : τ x ∈ I :=
    D.base.regularAdjoint_mem_of_isElliptic hγ hell I hI hx
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : E, D.baseConj e₀ ≠ e₀ := by
    by_contra h
    push Not at h
    have he : D.baseConj = 1 := AlgEquiv.ext h
    have hord := D.baseConj_cyclic.2.2.2.1
    rw [he, orderOf_one] at hord
    omega
  have hu : IsUnit (τ (ι e₀) - ι e₀) := by
    rw [hι, ← map_sub]
    exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr he₀)).map ι
  obtain ⟨p, -, hp⟩ := h
  let c := p.val.2
  have hNc : Units.map (Algebra.norm F : L →* F) c = ν := hp.symm
  have hγν := D.regularElement_mul_adjoint hγ
  obtain ⟨c', x₁, hx₁, hc'⟩ : ∃ (c' : Lˣ) (x₁ : (A ⊗[F] L)ˣ),
      (x₁ : A ⊗[F] L) * Algebra.TensorProduct.congr τ (AlgEquiv.refl : L ≃ₐ[F] L) x₁ =
        1 ⊗ₜ[F] (c' : L) ∧ Algebra.norm F (c' : L) = ν := by
    by_cases hEven : ∀ i : D.extension.I, Even (Module.finrank F (D.extension.B i))
    · obtain ⟨x₁, hx₁⟩ := D.exists_mul_conj_eq_tmul_of_even_components hM τ ι hι c hEven
      exact ⟨c, x₁, hx₁, congrArg Units.val hNc⟩
    · push Not at hEven
      obtain ⟨i, hi⟩ := hEven
      exact D.extension.exists_mul_conj_eq_tmul_of_odd_component τ
        (D.regularElementUnit hγ) ν hγν c hNc i (Nat.not_even_iff_odd.mp hi)
  obtain ⟨x, hx, hnorm⟩ := exists_mul_eq_tmul_of_etale τ hτ hmax ι e₀ hu
    (normalizedUnitOrder F) (D.mem_base_norm_range_iff_even hM) D.cyclic
    D.extension.mem_norm_range_of_order_zero (D.regularElement γ) ν hγν x₁ c' hx₁ hc'
  obtain ⟨δ, hδ⟩ := D.exists_norm_eq_baseChange_of_tensor hγ x c' hx hnorm
  exact ⟨δ, D.isNormOf_of_norm_eq hδ⟩

end UnramifiedSimilitudeDatum

/-- A regular elliptic similitude is a norm exactly when its cocentre image is a norm. -/
theorem unramifiedSimilitudeEllipticNormCriterion :
    UnramifiedSimilitudeEllipticNormCriterion D := by
  intro γ hγ hell
  constructor
  · rintro ⟨δ, hδ⟩
    exact D.isCocentreNorm_of_isNormOf hδ
  · intro h
    by_cases hM : IsField D.base.M
    · exact D.exists_isNormOf_of_isCocentreNorm_field hM hγ hell h
    · obtain ⟨P⟩ := D.base.nonempty_splitCoefficients_iff.mpr hM
      exact D.exists_isNormOf_of_isCocentreNorm_split P (P.isRegularElliptic_fst hγ hell) h

end Langlands.BaseChange.Unitary
