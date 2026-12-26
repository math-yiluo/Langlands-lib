import Langlands.Stabilization.Descent.DescentDiagonal

/-! # Choice of the geometric cochain from adelic class surjectivity -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.Descent

open GroupScheme TwistedElliptic Endoscopy.LocalDuality Endoscopy.TwistedConjugacy
  Endoscopy.StableOrbit DescentDiagonal

universe u

section
variable {Γ S A T Q : Type u} [Group Γ] [TopologicalSpace Γ] [Group S] [Group A]
  [Group T] [Group Q] [MulDistribMulAction Γ S] [MulDistribMulAction Γ A]
  [MulDistribMulAction Γ T] [MulDistribMulAction Γ Q]

private theorem inverse_cocycle (P : A →* Q) (hp : ∀ (σ : Γ) a, P (σ • a) = σ • P a)
    (β : LocallyConstant Γ A) (hβ : ∀ σ τ, P (σ • β τ * β σ * (β (σ * τ))⁻¹) = 1) :
    ∃ c : Cocycle Γ Q, IsLocallyConstant c.val ∧ ∀ σ, c.val σ = P (β σ)⁻¹ := by
  refine ⟨⟨fun σ => P (β σ)⁻¹, ?_⟩, β.isLocallyConstant.comp (fun a => P a⁻¹), fun _ => rfl⟩
  intro σ τ
  have e := hβ σ τ
  rw [map_mul, map_inv, mul_inv_eq_one] at e
  simp only [map_inv, ← e, map_mul, hp, mul_inv_rev, smul_inv']

private theorem lift_inverse (diag : S →* A) (p : S →* T) (P : A →* Q) (j : T →* Q)
    (hi : Function.Injective diag) (hlc : ∀ m : A, IsLocallyConstant (fun σ : Γ => σ • m))
    (hp : ∀ (σ : Γ) a, p (σ • a) = σ • p a) (hP : ∀ (σ : Γ) a, P (σ • a) = σ • P a)
    (hj : ∀ (σ : Γ) a, j (σ • a) = σ • j a) (hsq : ∀ a, j (p a) = P (diag a))
    (sp : Function.Surjective p) (sP : Function.Surjective P)
    (hk : ∀ x, P x = 1 → ∃ a, p a = 1 ∧ diag a = x)
    (hs : Function.Surjective (mapContinuousH1 j hj))
    (β : LocallyConstant Γ A) (hβ : ∀ σ τ, P (σ • β τ * β σ * (β (σ * τ))⁻¹) = 1) :
    ∃ (m : A) (α : LocallyConstant Γ S), (∀ σ, diag (α σ) = m * (β σ)⁻¹ * (σ • m)⁻¹) ∧
      ∀ σ τ, p (α σ * (σ • α τ) * (α (σ * τ))⁻¹) = 1 := by
  obtain ⟨c, hl, hc⟩ := inverse_cocycle P hP β hβ
  obtain ⟨C, hC⟩ := hs (lcClass c hl)
  obtain ⟨d, _, hd⟩ := C.property
  have e : Quotient.mk (cohomologySetoid Γ Q) (mapCocycle j hj d) = Quotient.mk _ c :=
    (congrArg (mapH1 j hj) hd).trans (congrArg Subtype.val hC)
  obtain ⟨a, ha⟩ := Quotient.exact e
  obtain ⟨m, rfl⟩ := sP a
  let f (σ : Γ) := m * (β σ)⁻¹ * (σ • m)⁻¹
  have hf (σ : Γ) : P (f σ) = j (d.val σ) := by
    have ht : c.val σ = (P m)⁻¹ * j (d.val σ) * σ • P m := ha σ
    unfold f
    rw [map_mul, map_mul, map_inv P (σ • m), hP, ← hc, ht]
    group
  have hex (σ : Γ) : ∃ b, diag b = f σ ∧ p b = d.val σ := by
    obtain ⟨s, hs'⟩ := sp (d.val σ)
    have hk' : P ((diag s)⁻¹ * f σ) = 1 := by
      rw [map_mul, map_inv, ← hsq, hs', hf, inv_mul_cancel]
    obtain ⟨z, hz, hz'⟩ := hk _ hk'
    exact ⟨s*z, by rw [map_mul, hz', mul_inv_cancel_left], by rw [map_mul, hz, mul_one, hs']⟩
  choose b hb hb' using hex
  have hbLC : IsLocallyConstant b := by
    apply IsLocallyConstant.desc b diag _ hi
    rw [show diag ∘ b = f from funext hb]
    exact β.isLocallyConstant.comp₂ (hlc m) (fun x y => m * x⁻¹ * y⁻¹)
  refine ⟨m, ⟨b, hbLC⟩, hb, ?_⟩
  intro σ τ
  change p (b σ * (σ • b τ) * (b (σ * τ))⁻¹) = 1
  rw [map_mul, map_mul, map_inv, hp, hb', hb', hb', d.property, mul_inv_cancel]

end

/-- MW VII.7.7, the lift modulo the diagonal centre on p. 891. -/
theorem descentDiagonal : DescentDiagonalStatement.{u} := by
  intro F _ _ G _ _ hc
  let := Subgroup.normal_of_le_center hc
  let := quotientAction (Subgroup.center (Geom G)) (stable_center (Γ := Gal F))
  let := quotientAction (DescentDiagonal.center G) (stable G)
  intro hs β hβ
  have hinj : Function.Injective (Adelic.diagonal G) :=
    CocharacterDatum.affineMap_injective _ (Algebra.TensorProduct.includeLeft_injective
      (S := F) (NumberField.AdeleRing.algebraMap_injective (𝓞 F) F))
  have hlc (m : Points G) : IsLocallyConstant (fun σ : Gal F => σ • m) :=
    TensorGaloisPoint.conjugate_isLocallyConstant F (AlgebraicClosure F) 𝔸[F] G m
  have hj (σ : Gal F) (a : Geom G ⧸ Subgroup.center (Geom G)) :
      diagonal G (σ • a) = σ • diagonal G a := by
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (Geom G)) a
    exact congrArg (QuotientGroup.mk' (DescentDiagonal.center G)) (Adelic.action_diagonal G σ b).symm
  obtain ⟨m, α, he, hd⟩ := lift_inverse (Adelic.diagonal G)
    (QuotientGroup.mk' (Subgroup.center (Geom G))) (QuotientGroup.mk' (DescentDiagonal.center G))
    (diagonal G) hinj hlc (fun _ _ => rfl) (fun _ _ => rfl) hj (fun _ => rfl)
    (QuotientGroup.mk'_surjective _) (QuotientGroup.mk'_surjective _) (by
      intro x hx
      obtain ⟨b, hb, hb'⟩ := (QuotientGroup.eq_one_iff (N := DescentDiagonal.center G) x).mp hx
      exact ⟨b, (QuotientGroup.eq_one_iff _).mpr hb, hb'⟩) hs β
    (fun σ τ => (QuotientGroup.eq_one_iff _).mpr (hβ σ τ))
  exact ⟨m, α, he, fun σ τ => (QuotientGroup.eq_one_iff _).mp (hd σ τ)⟩

end Langlands.Stabilization.Descent
