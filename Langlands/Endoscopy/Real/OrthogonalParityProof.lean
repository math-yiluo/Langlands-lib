import Langlands.Endoscopy.Real.OrthogonalParityStatement
import Langlands.Endoscopy.Real.OrthogonalSectionProof
import Langlands.Endoscopy.Parameter.ParityChangeBasisProof
import Langlands.Endoscopy.Classical.EvenOrthogonalGeometry

/-! # The orthogonal image and transporters of even orthogonal sections -/

noncomputable section

open scoped Matrix

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Parameter

universe u

namespace OrthogonalParity

variable (m : ℕ)

/-- The model pairing as a complex bilinear form. -/
private def model : LinearMap.BilinForm ℂ (Space m ℂ) :=
  let B := form m (1 : ℂˣ)
  LinearMap.mk₂ ℂ B B.map_add_left B.map_smul_left B.map_add_right (fun a x y => by
    change B x (a • y) = a * B x y
    rw [B.map_smul_right, mul_comm]
    rfl)

private theorem model_nondegenerate : (model m).Nondegenerate := by
  have h := form_nondegenerate m (1 : ℂˣ)
  exact ⟨h, fun _ hy => h.eq_zero_of_right hy⟩

private theorem model_symm (x y : Space m ℂ) : model m x y = model m y x := by
  simpa only [Units.val_one, Int.cast_one, one_mul] using! (form m (1 : ℂˣ)).conj_swap y x

private theorem model_invariant (q : full m (1 : ℂˣ)) (x y : Space m ℂ) :
    model m (q.val x) (q.val y) = model m x y := q.property x y

/-- Interpret a matrix as an automorphism of the split space. -/
private def linearize : ComplexGL (2 * (m + 1)) ≃* (Space m ℂ ≃ₗ[ℂ] Space m ℂ) :=
  (Matrix.GeneralLinearGroup.toLin' (orthogonalBasis m)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ (Space m ℂ))

private theorem linearize_orthogonalGL (q : full m (1 : ℂˣ)) :
    linearize m (orthogonalGL m q) = q.val :=
  (linearize m).apply_symm_apply q.val

private theorem linearize_apply (g : ComplexGL (2 * (m + 1))) (x : Space m ℂ) :
    (orthogonalBasis m).equivFun (linearize m g x) = g.val *ᵥ (orthogonalBasis m).equivFun x :=
  (orthogonalBasis m).equivFun.apply_symm_apply _

private theorem linearize_det (g : ComplexGL (2 * (m + 1))) :
    LinearEquiv.det (linearize m g) = Matrix.GeneralLinearGroup.det g := by
  apply Units.ext
  rw [LinearEquiv.coe_det]
  exact LinearMap.det_toLin (orthogonalBasis m) g.val

variable {m} {Γ : Type u} [Group Γ] {χ : Γ →* ℤˣ}

/-- Untwisted parity one in the coordinates of the model. -/
private theorem parity_iff (ρ : Γ →* ComplexGL (2 * (m + 1))) :
    HasParity (.untwisted Γ) ρ 1 ↔
      ∃ B : LinearMap.BilinForm ℂ (Space m ℂ), B.Nondegenerate ∧
        (∀ x y, B x y = B y x) ∧
        ∀ γ x y, B (linearize m (ρ γ) x) (linearize m (ρ γ) y) = B x y := by
  let e := (orthogonalBasis m).equivFun
  constructor
  · rintro ⟨_, B, ⟨hb, hi⟩, hs⟩
    refine ⟨LinearMap.BilinForm.congr e.symm B, hb.congr e.symm, ?_, ?_⟩
    · intro x y
      change B (e x) (e y) = B (e y) (e x)
      simpa [ConjugationData.untwisted] using hs (e x) (e y)
    · intro γ x y
      change B (e (linearize m (ρ γ) x)) (e (linearize m (ρ γ) y)) = B (e x) (e y)
      rw [linearize_apply, linearize_apply]
      exact hi γ (e x) (e y)
  · rintro ⟨B, hb, hs, hi⟩
    refine ⟨Or.inl rfl, LinearMap.BilinForm.congr e B, ⟨hb.congr e, ?_⟩, ?_⟩
    · intro γ x y
      obtain ⟨x, rfl⟩ := e.surjective x
      obtain ⟨y, rfl⟩ := e.surjective y
      change B (e.symm ((ρ γ).val *ᵥ e x)) (e.symm ((ρ γ).val *ᵥ e y)) =
        B (e.symm (e x)) (e.symm (e y))
      rw [← linearize_apply, ← linearize_apply]
      simpa only [e, LinearEquiv.symm_apply_apply] using hi γ x y
    · intro x y
      simpa [ConjugationData.untwisted, LinearMap.BilinForm.congr_apply] using
        hs (e.symm x) (e.symm y)

private theorem linearize_toGL (φ : OrthogonalSection m χ) (γ : Γ) :
    linearize m (φ.toGL γ) = (φ.toFull γ).val :=
  linearize_orthogonalGL m (φ.toFull γ)

private theorem section_parity (φ : OrthogonalSection m χ) :
    ForEvenO (m + 1) (complexSign χ) φ.toGL := by
  obtain ⟨e, he⟩ := (orthogonalSection m χ).1
  constructor
  · refine (parity_iff φ.toGL).mpr ⟨model m, model_nondegenerate m, model_symm m, ?_⟩
    intro γ x y
    rw [linearize_toGL]
    exact model_invariant m _ x y
  · apply MonoidHom.ext
    intro γ
    apply Units.ext
    rw [MonoidHom.comp_apply, ← linearize_det, linearize_toGL, ← he φ]
    exact (e φ).property γ

/-- A representation already preserving the model gives a section in the same basis. -/
private theorem section_of_model (σ : Γ →* ComplexGL (2 * (m + 1)))
    (hd : Matrix.GeneralLinearGroup.det.comp σ = complexSign χ)
    (hi : ∀ γ x y, model m (linearize m (σ γ) x) (linearize m (σ γ) y) = model m x y) :
    ∃ φ : OrthogonalSection m χ, φ.toGL = σ := by
  let r : Γ →* full m (1 : ℂˣ) :=
    ((linearize m).toMonoidHom.comp σ).codRestrict _ hi
  have hr (γ : Γ) : (det m (1 : ℂˣ) (r γ)).val = ((χ γ : ℤ) : ℂ) := by
    change (LinearEquiv.det (linearize m (σ γ))).val = _
    rw [linearize_det]
    exact congrArg Units.val (DFunLike.congr_fun hd γ)
  obtain ⟨e, he⟩ := (orthogonalSection m χ).1
  obtain ⟨φ, hφ⟩ := e.surjective ⟨r, hr⟩
  refine ⟨φ, MonoidHom.ext fun γ => (linearize m).injective ?_⟩
  rw [linearize_toGL, ← he φ, hφ]
  rfl

/-- Align the invariant form with the model before applying the section comparison. -/
private theorem image_iff (χ : Γ →* ℤˣ) (ρ : Γ →* ComplexGL (2 * (m + 1))) :
    ForEvenO (m + 1) (complexSign χ) ρ ↔
      ∃ (φ : OrthogonalSection m χ) (g : ComplexGL (2 * (m + 1))),
        ∀ γ, g * φ.toGL γ = ρ γ * g := by
  constructor
  · rintro ⟨hp, hd⟩
    obtain ⟨D, hD, sD, iD⟩ := (parity_iff ρ).mp hp
    obtain ⟨T, _, hT⟩ := invariant_symmetric_congruence
      (fun _ : Unit => LinearEquiv.refl ℂ (Space m ℂ)) (model m) D
      (model_nondegenerate m) hD (model_symm m) sD (by intros; rfl) (by intros; rfl)
    obtain ⟨P, hP⟩ := (linearize m).surjective T
    have hd' := (parityChangeBasis Γ (.untwisted Γ) _ ρ P).2.2.trans hd
    obtain ⟨φ, hφ⟩ := section_of_model (Parameter.changeBasis ρ P) hd' (by
      intro γ x y
      obtain ⟨x, rfl⟩ := T.surjective x
      obtain ⟨y, rfl⟩ := T.surjective y
      have h (z : Space m ℂ) : linearize m (Parameter.changeBasis ρ P γ) (T z) =
          T (linearize m (ρ γ) z) := by
        change linearize m (P * ρ γ * P⁻¹) (T z) = _
        rw [map_mul, map_mul, map_inv, hP]
        change T (linearize m (ρ γ) (T.symm (T z))) = _
        rw [LinearEquiv.symm_apply_apply]
      rw [h, h, hT, hT, iD])
    refine ⟨φ, P⁻¹, fun γ => ?_⟩
    rw [hφ]
    change P⁻¹ * (P * ρ γ * P⁻¹) = _
    rw [← mul_assoc, inv_mul_cancel_left]
  · rintro ⟨φ, g, hg⟩
    have he : ρ = Parameter.changeBasis φ.toGL g := by
      apply MonoidHom.ext
      intro γ
      change ρ γ = g * φ.toGL γ * g⁻¹
      rw [hg, mul_inv_cancel_right]
    obtain ⟨hp, hd⟩ := section_parity φ
    obtain ⟨_, hp', hd'⟩ := parityChangeBasis Γ (.untwisted Γ) _ φ.toGL g
    rw [he]
    exact ⟨(hp' 1).mpr hp, hd'.trans hd⟩

/-- Correct a linear intertwiner by an automorphism commuting with the source action. -/
private theorem isometric_intertwiner (φ ψ : OrthogonalSection m χ)
    (G : Space m ℂ ≃ₗ[ℂ] Space m ℂ)
    (hG : ∀ γ x, G ((φ.toFull γ).val x) = (ψ.toFull γ).val (G x)) :
    ∃ q : full m (1 : ℂˣ), ∀ γ, q * φ.toFull γ = ψ.toFull γ * q := by
  let D := LinearMap.BilinForm.congr G.symm (model m)
  have iD (γ x y) : D ((φ.toFull γ).val x) ((φ.toFull γ).val y) = D x y := by
    change model m (G ((φ.toFull γ).val x)) (G ((φ.toFull γ).val y)) = model m (G x) (G y)
    rw [hG, hG, model_invariant]
  obtain ⟨T, hcomm, hT⟩ := invariant_symmetric_congruence (fun γ => (φ.toFull γ).val)
    (model m) D (model_nondegenerate m) ((model_nondegenerate m).congr G.symm)
    (model_symm m) (fun x y => model_symm m (G x) (G y))
    (fun γ => model_invariant m (φ.toFull γ)) iD
  have hq : T.symm.trans G ∈ full m (1 : ℂˣ) := by
    intro x y
    change D (T.symm x) (T.symm y) = model m x y
    rw [← hT, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  refine ⟨⟨T.symm.trans G, hq⟩, fun γ => Subtype.ext (LinearEquiv.ext fun x => ?_)⟩
  obtain ⟨x, rfl⟩ := T.surjective x
  change G (T.symm ((φ.toFull γ).val (T x))) = (ψ.toFull γ).val (G (T.symm (T x)))
  rw [← hcomm, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, hG]

private theorem transporter_iff (φ ψ : OrthogonalSection m χ) :
    (∃ g : ComplexGL (2 * (m + 1)), ∀ γ, g * φ.toGL γ = ψ.toGL γ * g) ↔
      ∃ (h : dual m) (a : ℤˣ), φ.Intertwines ψ h a := by
  have transports := ((orthogonalSection m χ).2 φ).2.1 ψ
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨q, hq⟩ := isometric_intertwiner φ ψ (linearize m g) (by
      intro γ x
      have h := congrArg (linearize m) (hg γ)
      rw [map_mul, map_mul, linearize_toGL, linearize_toGL] at h
      exact DFunLike.congr_fun h x)
    obtain ⟨s, rfl⟩ := (assemble_bijective m (1 : ℂˣ)).surjective q
    exact ⟨s.left, s.right, (transports s).mp hq⟩
  · rintro ⟨h, a, ha⟩
    have hq := (transports ⟨h, a⟩).mpr ha
    refine ⟨orthogonalGL m (assemble m (1 : ℂˣ) ⟨h, a⟩), fun γ => ?_⟩
    have hγ := congrArg (orthogonalGL m) (hq γ)
    rw [map_mul, map_mul] at hγ
    exact hγ

end OrthogonalParity

/-- Parity and determinant characterize the standard images up to linear equivalence.
Two such images are equivalent exactly when there is a transporter of some sign. -/
theorem orthogonalParity : OrthogonalParityStatement.{u} := by
  intro m Γ _ χ
  exact ⟨OrthogonalParity.image_iff χ, OrthogonalParity.transporter_iff⟩

end Langlands.Endoscopy.Real
