import Langlands.Endoscopy.LieKernel.TwistGalois
import Langlands.GroupScheme.Lie.BilinearFormExtensionInvariance

/-! # Transport of invariant forms through a twist

Let `F` be an infinite field, `K / F` a Galois extension with `K` algebraically closed, `G` a
connected reductive group over `F`, `S` an affine group of finite type over `F`, and
`φ : G_K ≅ S_K` an isomorphism of base changes inducing `ψ : G(K) ≃* S(K)` on points, such that
for every `σ ∈ Aut(K/F)` there is `c_σ ∈ S(K)` with `ψ(σ z) = c_σ σ(ψ z) c_σ⁻¹`. Every
`Ad(G(F))`-invariant bilinear form `B` on the Lie algebra of `G` over `F` is carried by the
differential of `φ` to the extension of an `Ad(S(F))`-invariant bilinear form `D` on the Lie
algebra of `S` over `F` (`exists_transport_form`); `D` is symmetric or nondegenerate when `B` is. -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.LieKernel

open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison Langlands.GroupScheme.Lie

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)

variable {G S : GroupScheme (Spec (CommRingCat.of F))}

/-- The extension of `B` to `K`, transported along the differential of `φ : G_K ≅ S_K`. -/
def transportedForm [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [LocallyOfFiniteType G.X.hom]
    (B : LinearMap.BilinForm F (Additive (lieKernel G F))) (φ : (BC).obj G ≅ (BC).obj S) :
    LinearMap.BilinForm K (Additive (lieKernel S K)) :=
  LinearMap.BilinForm.congr (baseChangeIsoDifferential F K φ) (formExtension B K)

theorem transportedForm_apply [IsAffineHom G.X.hom] [IsAffineHom S.X.hom]
    [LocallyOfFiniteType G.X.hom]
    (B : LinearMap.BilinForm F (Additive (lieKernel G F)))
    (φ : (BC).obj G ≅ (BC).obj S) (x y : Additive (lieKernel S K)) :
    transportedForm B φ x y = formExtension B K ((baseChangeIsoDifferential F K φ).symm x)
      ((baseChangeIsoDifferential F K φ).symm y) := rfl

theorem transportedForm_differential [IsAffineHom G.X.hom] [IsAffineHom S.X.hom]
    [LocallyOfFiniteType G.X.hom]
    (B : LinearMap.BilinForm F (Additive (lieKernel G F)))
    (φ : (BC).obj G ≅ (BC).obj S) (x y : Additive (lieKernel G K)) :
    transportedForm B φ (baseChangeIsoDifferential F K φ x) (baseChangeIsoDifferential F K φ y) =
      formExtension B K x y := by
  rw [transportedForm_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- The transported form is invariant under the adjoint action of `S(K)`. -/
theorem transportedForm_adjoint [IsAffineHom G.X.hom] [IsAffineHom S.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [Infinite F] (hG : IsConnectedReductive G)
    (B : LinearMap.BilinForm F (Additive (lieKernel G F)))
    (hB : ∀ (g : Lie.AffinePoints G F) (x y : Additive (lieKernel G F)),
      B (adjoint G F g x) (adjoint G F g y) = B x y)
    (φ : (BC).obj G ≅ (BC).obj S)
    (ψ : G.affinePoints (CommAlgCat.of F K) ≃* S.affinePoints (CommAlgCat.of F K))
    (hψ : ∀ x, affinePointsBaseChangeMulEquiv F K K S (ψ x) =
      affinePointsTarget _ φ.hom (CommAlgCat.of K K) (affinePointsBaseChangeMulEquiv F K K G x))
    (s : Lie.AffinePoints S K) (x y : Additive (lieKernel S K)) :
    transportedForm B φ (adjoint S K s x) (adjoint S K s y) = transportedForm B φ x y := by
  obtain ⟨g, rfl⟩ := ψ.surjective s
  obtain ⟨x, rfl⟩ := (baseChangeIsoDifferential F K φ).surjective x
  obtain ⟨y, rfl⟩ := (baseChangeIsoDifferential F K φ).surjective y
  rw [← baseChangeIsoDifferential_adjoint F K φ ψ hψ, ← baseChangeIsoDifferential_adjoint F K φ ψ hψ,
    transportedForm_differential, transportedForm_differential]
  exact formExtension_adjoint B hG hB K g x y

/-- The transported form is Galois equivariant. -/
theorem transportedForm_galois [IsAffineHom G.X.hom] [IsAffineHom S.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [IsAlgClosed K] [Infinite F] [IsReduced ((BC).obj G).X.left]
    (hG : IsConnectedReductive G) (B : LinearMap.BilinForm F (Additive (lieKernel G F)))
    (hB : ∀ (g : Lie.AffinePoints G F) (x y : Additive (lieKernel G F)),
      B (adjoint G F g x) (adjoint G F g y) = B x y)
    (φ : (BC).obj G ≅ (BC).obj S)
    (ψ : G.affinePoints (CommAlgCat.of F K) ≃* S.affinePoints (CommAlgCat.of F K))
    (hψ : ∀ x, affinePointsBaseChangeMulEquiv F K K S (ψ x) =
      affinePointsTarget _ φ.hom (CommAlgCat.of K K) (affinePointsBaseChangeMulEquiv F K K G x))
    (σ : K ≃ₐ[F] K) (c : S.affinePoints (CommAlgCat.of F K))
    (hc : ∀ z, ψ (GaloisPoint.conjugate F K G σ z) =
      c * GaloisPoint.conjugate F K S σ (ψ z) * c⁻¹)
    (x y : Additive (lieKernel S K)) :
    transportedForm B φ (lieKernelMapLinear S σ.toAlgHom x) (lieKernelMapLinear S σ.toAlgHom y) =
      σ (transportedForm B φ x y) := by
  obtain ⟨x, rfl⟩ := (baseChangeIsoDifferential F K φ).surjective x
  obtain ⟨y, rfl⟩ := (baseChangeIsoDifferential F K φ).surjective y
  rw [← adjoint_baseChangeIsoDifferential_galois σ φ ψ hψ c hc x,
    ← adjoint_baseChangeIsoDifferential_galois σ φ ψ hψ c hc y,
    transportedForm_adjoint hG B hB φ ψ hψ, transportedForm_differential,
    transportedForm_differential]
  exact formExtension_map B σ.toAlgHom x y

/-- An invariant form on the Lie algebra of `G` over `F` is carried by the differential of a
twist `φ : G_K ≅ S_K` whose Galois conjugates are inner to the extension of an invariant form
on the Lie algebra of `S` over `F`. -/
theorem exists_transport_form [IsAffineHom G.X.hom] [IsAffineHom S.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [IsAlgClosed K] [IsGalois F K] [Infinite F]
    [IsReduced ((BC).obj G).X.left] (hG : IsConnectedReductive G)
    (B : LinearMap.BilinForm F (Additive (lieKernel G F)))
    (hB : ∀ (g : Lie.AffinePoints G F) (x y : Additive (lieKernel G F)),
      B (adjoint G F g x) (adjoint G F g y) = B x y)
    (φ : (BC).obj G ≅ (BC).obj S)
    (ψ : G.affinePoints (CommAlgCat.of F K) ≃* S.affinePoints (CommAlgCat.of F K))
    (hψ : ∀ x, affinePointsBaseChangeMulEquiv F K K S (ψ x) =
      affinePointsTarget _ φ.hom (CommAlgCat.of K K) (affinePointsBaseChangeMulEquiv F K K G x))
    (c : (K ≃ₐ[F] K) → S.affinePoints (CommAlgCat.of F K))
    (hc : ∀ σ z, ψ (GaloisPoint.conjugate F K G σ z) =
      c σ * GaloisPoint.conjugate F K S σ (ψ z) * (c σ)⁻¹) :
    ∃ D : LinearMap.BilinForm F (Additive (lieKernel S F)),
      formExtension D K = transportedForm B φ ∧
      (∀ (g : Lie.AffinePoints S F) (x y : Additive (lieKernel S F)),
        D (adjoint S F g x) (adjoint S F g y) = D x y) ∧
      (B.IsSymm → D.IsSymm) ∧ (B.Nondegenerate → D.Nondegenerate) := by
  obtain ⟨D, hD⟩ := exists_formExtension_eq_of_galois K (transportedForm B φ)
    fun σ x y => transportedForm_galois hG B hB φ ψ hψ σ (c σ) (hc σ) x y
  refine ⟨D, hD, ?_, fun hs => ?_, fun hn => ?_⟩
  · refine adjoint_invariant_of_formExtension D K fun g x y => ?_
    rw [hD]
    exact transportedForm_adjoint hG B hB φ ψ hψ _ x y
  · refine isSymm_of_formExtension D K ?_
    rw [hD]
    refine ⟨fun x y => ?_⟩
    rw [transportedForm_apply, transportedForm_apply]
    exact (formExtension_isSymm B hs K).eq _ _
  · rw [← formExtension_nondegenerate_iff D K, hD]
    exact (LinearMap.BilinForm.nondegenerate_congr_iff _).mpr
      ((formExtension_nondegenerate_iff B K).mpr hn)

end Langlands.Endoscopy.LieKernel
