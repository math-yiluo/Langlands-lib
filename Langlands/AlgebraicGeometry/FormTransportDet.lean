import Langlands.AlgebraicGeometry.RelativeFormTransport
import Mathlib.LinearAlgebra.Determinant

/-! # Determinants of transported frames of relative one-forms -/

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry Opposite

namespace Langlands.Scheme

open Langlands.Scheme.Modules

section Semilinear

variable {A A' M M' : Type*} [CommRing A] [CommRing A'] [AddCommGroup M] [Module A M]
  [AddCommGroup M'] [Module A' M'] {σ : A →+* A'} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Chain rule for determinants along a semilinear map**: for a `σ`-semilinear map
`F : M → M'`, bases `β` of `M` and `ψ` of `M'` and a family `v` in `M`,
`ψ.det (F ∘ v) = ψ.det (F ∘ β) * σ (β.det v)`. -/
theorem det_comp_semilinear (F : M →ₛₗ[σ] M') (β : Module.Basis κ A M)
    (ψ : Module.Basis κ A' M') (v : κ → M) :
    ψ.det (F ∘ v) = ψ.det (F ∘ β) * σ (β.det v) := by
  rw [Module.Basis.det_apply, Module.Basis.det_apply, Module.Basis.det_apply, RingHom.map_det,
    ← Matrix.det_mul]
  congr 1
  ext i k
  rw [Matrix.mul_apply, Module.Basis.toMatrix_apply]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Module.Basis.toMatrix_apply,
    Function.comp_apply]
  conv_lhs => rw [← β.sum_repr (v k)]
  rw [map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.map_smulₛₗ, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- If a semilinear map `F` sends a basis `β` to a basis `ψ`, then the determinant with respect
to `ψ` of the image of a family is the image of its determinant with respect to `β`. -/
theorem det_comp_semilinear_of_eq (F : M →ₛₗ[σ] M') (β : Module.Basis κ A M)
    (ψ : Module.Basis κ A' M') (hψ : ∀ i, F (β i) = ψ i) (v : κ → M) :
    ψ.det (F ∘ v) = σ (β.det v) := by
  rw [det_comp_semilinear F β ψ v]
  have : F ∘ β = ψ := funext hψ
  rw [this, Module.Basis.det_self, one_mul]

end Semilinear

section Frame

variable {X Y T S : AlgebraicGeometry.Scheme.{u}} {fX : X ⟶ T} {fY : Y ⟶ S} (b : T ⟶ S)
  {κ : Type u} [Fintype κ] [DecidableEq κ]

/-- **Frame identity**: let `g, g' : X ⟶ Y` be morphisms over `b : T ⟶ S` which transport the
members of a global frame `E` of `Ω_{Y/S}` to the same forms on `X`. For bases `β` and `β'` of
the relative one-forms on opens `N` and `N'` of `Y`, and a basis `ψ` of the relative one-forms on
an open `G` of `X` that is the transport of `β'` along `g'`, the determinant of the transport of
`β` along `g` with respect to `ψ` is the quotient of the pulled-back determinants of `E` with
respect to `β'` and `β`. -/
theorem appLE_det_mul_det_formTransport
    (E : SheafOfModules.free (R := Y.ringCatSheaf) κ ≅ relativeDifferentials fY)
    (g g' : X ⟶ Y) (w : g ≫ fY = fX ≫ b) (w' : g' ≫ fY = fX ≫ b)
    {N N' : Y.Opens} {G : X.Opens} (hN : G ≤ g ⁻¹ᵁ N) (hN' : G ≤ g' ⁻¹ᵁ N')
    (β : Module.Basis κ Γ(Y, N) Γ(relativeDifferentials fY, N))
    (β' : Module.Basis κ Γ(Y, N') Γ(relativeDifferentials fY, N'))
    (ψ : Module.Basis κ Γ(X, G) Γ(relativeDifferentials fX, G))
    (hψ : ∀ i, formTransport g' b w' hN' (β' i) = ψ i)
    (hinv : ∀ k, formTransport g b w (hN.trans (g.preimage_mono le_top))
        (globalSectionBasis E ⊤ k) =
      formTransport g' b w' (hN'.trans (g'.preimage_mono le_top)) (globalSectionBasis E ⊤ k)) :
    g.appLE N G hN (β.det (globalSectionBasis E N)) *
        ψ.det (fun i => formTransport g b w hN (β i)) =
      g'.appLE N' G hN' (β'.det (globalSectionBasis E N')) := by
  have hE : ∀ k, formTransport g b w hN (globalSectionBasis E N k) =
      formTransport g' b w' hN' (globalSectionBasis E N' k) := by
    intro k
    rw [← globalSectionBasis_restrict E (le_top : N ≤ ⊤),
      ← globalSectionBasis_restrict E (le_top : N' ≤ ⊤), formTransport_of_restrict,
      formTransport_of_restrict]
    exact hinv k
  have h₁ := det_comp_semilinear (formTransport g b w hN) β ψ (globalSectionBasis E N)
  have h₂ := det_comp_semilinear_of_eq (formTransport g' b w' hN') β' ψ hψ
    (globalSectionBasis E N')
  have h₃ : (formTransport g b w hN) ∘ (globalSectionBasis E N) =
      (formTransport g' b w' hN') ∘ (globalSectionBasis E N') := funext hE
  rw [h₃, h₂] at h₁
  rw [h₁, mul_comm]
  rfl

end Frame

end Langlands.Scheme
