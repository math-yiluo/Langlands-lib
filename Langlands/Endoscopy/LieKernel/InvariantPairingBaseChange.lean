import Langlands.Endoscopy.LieKernel.Comparison
import Langlands.GroupScheme.Lie.RationalInvariantForm

/-! # Invariant pairings from invariant forms over an extension field

Let `K / F` be a field extension with `F` infinite and `M` an affine group scheme of finite type
over `F`. A symmetric nondegenerate form on `Lie(M)(K)`, invariant under the adjoint action of
`M(K)`, whose values on finitely or infinitely many pairs of `F`-rational vectors lie in `F`,
gives an invariant pairing on `Lie(M)(F)` with the same values on those pairs
(`exists_pairing_of_extension`). The same holds for forms on the Lie algebra `Lie(M_K)(K)` of the
base change, transported to `Lie(M)(K)` through the base change identification
(`exists_pairing_of_baseChange`). -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieKernel

open Langlands.GroupScheme Langlands.GroupScheme.Lie

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- A symmetric nondegenerate `M(K)`-invariant form on `Lie(M)(K)` taking prescribed values in `F`
on pairs of rational vectors yields an invariant pairing on `Lie(M)(F)` with these values. -/
theorem exists_pairing_of_extension [Infinite F] {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    (D : LinearMap.BilinForm K (Additive (lieKernel M K))) (hsymm : D.IsSymm)
    (hD : D.Nondegenerate)
    (hinv : ∀ (g : AffinePoints M K) (x y : Additive (lieKernel M K)),
      D (adjoint M K g x) (adjoint M K g y) = D x y)
    {I : Type*} (x y : I → Additive (lieKernel M F)) (r : I → F)
    (h : ∀ i, D (lieKernelMapLinear M (Algebra.ofId F K) (x i))
        (lieKernelMapLinear M (Algebra.ofId F K) (y i)) = algebraMap F K (r i)) :
    ∃ P : Pairing M, ∀ i, P.form (x i) (y i) = r i := by
  obtain ⟨B, hs, hnd, hB, hr⟩ :=
    exists_invariant_form_of_extension K D hD hsymm (fun g x y => hinv _ x y) x y r h
  exact ⟨⟨B, hs, hnd, fun g x y => hB _ x y⟩, hr⟩

/-- The base change identification `Lie(M_K)(K) ≃ Lie(M)(K)` intertwines the adjoint actions, so
a form on `Lie(M_K)(K)` invariant under `M_K(K)` pulls back to a form on `Lie(M)(K)` invariant
under `M(K)`. -/
theorem baseChange_form_adjoint {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom M.X.hom]
    [IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom]
    (D : LinearMap.BilinForm K
      (Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap F K)).obj M) K)))
    (hinv : ∀ (g : AffinePoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj M) K)
      (x y : Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap F K)).obj M) K)),
      D (adjoint _ K g x) (adjoint _ K g y) = D x y)
    (g : AffinePoints M K) (x y : Additive (lieKernel M K)) :
    D.compl₁₂ (kernelBaseChangeLinearEquiv F K M K).symm.toLinearMap
        (kernelBaseChangeLinearEquiv F K M K).symm.toLinearMap (adjoint M K g x)
        (adjoint M K g y) =
      D.compl₁₂ (kernelBaseChangeLinearEquiv F K M K).symm.toLinearMap
        (kernelBaseChangeLinearEquiv F K M K).symm.toLinearMap x y := by
  set κ := kernelBaseChangeLinearEquiv F K M K
  have hκ : ∀ z, κ.symm (adjoint M K g z) =
      adjoint _ K ((affineBaseChangeEquiv F K M K).symm g) (κ.symm z) := by
    intro z
    apply κ.injective
    rw [LinearEquiv.apply_symm_apply, kernelBaseChangeLinearEquiv_adjoint,
      MulEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, hκ, hinv]

/-- Conversely, a form on `Lie(M)(K)` invariant under `M(K)` pulls back along the base change
identification to a form on `Lie(M_K)(K)` invariant under `M_K(K)`. -/
theorem form_baseChange_adjoint {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom M.X.hom]
    [IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom]
    (D : LinearMap.BilinForm K (Additive (lieKernel M K)))
    (hinv : ∀ (g : AffinePoints M K) (x y : Additive (lieKernel M K)),
      D (adjoint M K g x) (adjoint M K g y) = D x y)
    (g : AffinePoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj M) K)
    (x y : Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap F K)).obj M) K)) :
    D.compl₁₂ (kernelBaseChangeLinearEquiv F K M K).toLinearMap
        (kernelBaseChangeLinearEquiv F K M K).toLinearMap (adjoint _ K g x) (adjoint _ K g y) =
      D.compl₁₂ (kernelBaseChangeLinearEquiv F K M K).toLinearMap
        (kernelBaseChangeLinearEquiv F K M K).toLinearMap x y := by
  simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, kernelBaseChangeLinearEquiv_adjoint,
    hinv]

/-- A symmetric nondegenerate `M_K(K)`-invariant form on `Lie(M_K)(K)` taking prescribed values in
`F` on the images of pairs of rational vectors yields an invariant pairing on `Lie(M)(F)` with
these values. -/
theorem exists_pairing_of_baseChange [Infinite F] {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    [IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom]
    (D : LinearMap.BilinForm K
      (Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap F K)).obj M) K)))
    (hsymm : D.IsSymm) (hD : D.Nondegenerate)
    (hinv : ∀ (g : AffinePoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj M) K)
      (x y : Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap F K)).obj M) K)),
      D (adjoint _ K g x) (adjoint _ K g y) = D x y)
    {I : Type*} (x y : I → Additive (lieKernel M F)) (r : I → F)
    (h : ∀ i, D ((kernelBaseChangeLinearEquiv F K M K).symm
          (lieKernelMapLinear M (Algebra.ofId F K) (x i)))
        ((kernelBaseChangeLinearEquiv F K M K).symm
          (lieKernelMapLinear M (Algebra.ofId F K) (y i))) = algebraMap F K (r i)) :
    ∃ P : Pairing M, ∀ i, P.form (x i) (y i) = r i := by
  set κ := kernelBaseChangeLinearEquiv F K M K
  refine exists_pairing_of_extension (D.compl₁₂ κ.symm.toLinearMap κ.symm.toLinearMap)
    ⟨fun a b => hsymm.eq _ _⟩ ⟨fun a ha => ?_, fun a ha => ?_⟩ (baseChange_form_adjoint D hinv)
    x y r h
  · have h0 : κ.symm a = 0 := hD.1 _ fun c => by simpa using ha (κ c)
    simpa using h0
  · have h0 : κ.symm a = 0 := hD.2 _ fun c => by simpa using ha (κ c)
    simpa using h0

end Langlands.Endoscopy.LieKernel
