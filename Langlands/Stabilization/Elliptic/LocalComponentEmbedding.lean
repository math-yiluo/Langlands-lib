import Langlands.Stabilization.Elliptic.TorusPairingAssembly
import Langlands.Stabilization.Elliptic.AdelicTorusAssembly

/-! # Local components of an adelic cocycle for different place embeddings -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Elliptic.TorusTransfer

open Global GroupScheme Galois Endoscopy Endoscopy.LocalDuality TwistedConjugacy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Local

variable (F : Type) [Field F] [NumberField F] (L : Type) [Field L] [Algebra F L]
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (p : Adeles F →ₐ[F] L)

local notation "K" => AlgebraicClosure F
local notation "M" => AlgebraicClosure L

theorem localProjection_comp (j : K →ₐ[F] M) (τ : Gal(K/F)) :
    localProjection F L p (j.comp (τ : K →ₐ[F] K)) =
      (localProjection F L p j).comp (TensorGaloisPoint.coefficientConjugate F K (Adeles F) τ) := by
  apply Algebra.TensorProduct.ext'
  intro a b
  simp [localProjection, TensorGaloisPoint.coefficientConjugate]

theorem localPoint_comp (j : K →ₐ[F] M) (τ : Gal(K/F)) (a : OverAdeles F T.toGrp) :
    localPoint F L T p (j.comp (τ : K →ₐ[F] K)) a =
      localPoint F L T p j (TensorGaloisPoint.conjugate F K (Adeles F) T.toGrp τ a) := by
  unfold localPoint TensorGaloisPoint.conjugate
  rw [localProjection_comp]
  exact Lie.affineMap_comp T.toGrp _ _ a

theorem localProjection_decomposition (j : K →ₐ[F] M) (σ : Gal(M/L)) :
    (localProjection F L p j).comp (TensorGaloisPoint.coefficientConjugate F K (Adeles F)
      (decompositionMonoidHom L j σ)) =
        ((σ.restrictScalars F : M ≃ₐ[F] M) : M →ₐ[F] M).comp (localProjection F L p j) := by
  apply Algebra.TensorProduct.ext'
  intro a b
  simp [localProjection, TensorGaloisPoint.coefficientConjugate, decompositionMonoidHom_apply]

theorem localPoint_decomposition (j : K →ₐ[F] M) (σ : Gal(M/L)) (a : OverAdeles F T.toGrp) :
    localPoint F L T p j (TensorGaloisPoint.conjugate F K (Adeles F) T.toGrp
      (decompositionMonoidHom L j σ) a) = σ • localPoint F L T p j a := by
  unfold localPoint TensorGaloisPoint.conjugate
  have h := Lie.affineMap_comp T.toGrp (TensorGaloisPoint.coefficientConjugate F K (Adeles F)
    (decompositionMonoidHom L j σ)) (localProjection F L p j) a
  rw [localProjection_decomposition] at h
  exact h.symm.trans (Lie.affineMap_comp T.toGrp (localProjection F L p j) _ a)

/-- Composing the embedding with a global automorphism changes the local cocycle by the
coboundary of the projection of the value at that automorphism. -/
theorem isLocalComponent_comp {b : Gal(K/F) → OverAdeles F T.toGrp} (hb : IsAdelicCocycle F T b)
    (j : K →ₐ[F] M) (τ : Gal(K/F)) {c : LocalTorusH1 F L T}
    (h : IsLocalComponent F L T p j b c) :
    IsLocalComponent F L T p (j.comp (τ : K →ₐ[F] K)) b c := by
  obtain ⟨w, hw, rfl, he⟩ := h
  let a := localPoint F L T p j (b τ)
  have key : ∀ σ, localPoint F L T p (j.comp (τ : K →ₐ[F] K))
      (b (decompositionMonoidHom L (j.comp (τ : K →ₐ[F] K)) σ)) = a⁻¹ * w.val σ * σ • a := by
    intro σ
    have hd : decompositionMonoidHom L (j.comp (τ : K →ₐ[F] K)) σ =
        τ⁻¹ * decompositionMonoidHom L j σ * τ :=
      decompositionHom_comp j τ σ
    have h1 := hb.2 τ (τ⁻¹ * decompositionMonoidHom L j σ * τ)
    have h2 := hb.2 (decompositionMonoidHom L j σ) τ
    rw [show τ * (τ⁻¹ * decompositionMonoidHom L j σ * τ) = decompositionMonoidHom L j σ * τ by
      group, h2] at h1
    have h3 : TensorGaloisPoint.conjugate F K (Adeles F) T.toGrp τ
        (b (τ⁻¹ * decompositionMonoidHom L j σ * τ)) =
          (b τ)⁻¹ * b (decompositionMonoidHom L j σ) *
            TensorGaloisPoint.conjugate F K (Adeles F) T.toGrp (decompositionMonoidHom L j σ) (b τ) := by
      calc _ = (b τ)⁻¹ * (b τ * TensorGaloisPoint.conjugate F K (Adeles F) T.toGrp τ
              (b (τ⁻¹ * decompositionMonoidHom L j σ * τ))) := by group
        _ = _ := by rw [← h1]; group
    rw [hd, localPoint_comp, h3, map_mul, map_mul, map_inv, localPoint_decomposition, ← he]
  let w' : Cocycle Gal(M/L) (LocalPoints F L T) :=
    ⟨fun σ => localPoint F L T p (j.comp (τ : K →ₐ[F] K))
      (b (decompositionMonoidHom L (j.comp (τ : K →ₐ[F] K)) σ)), fun σ ρ => by
        simp only
        rw [key, key, key, w.property σ ρ, smul_mul', smul_mul', smul_inv', mul_smul]
        group⟩
  have hw' : IsLocallyConstant w'.val :=
    (hb.1.comp_continuous (continuous_decompositionMonoidHom (Kv := L) (j.comp (τ : K →ₐ[F] K)))).comp
      (localPoint F L T p (j.comp (τ : K →ₐ[F] K)))
  refine ⟨w', hw', ?_, fun σ => rfl⟩
  apply Subtype.ext
  exact (Quotient.sound (s := cohomologySetoid _ _) ⟨a, fun σ => key σ⟩).symm

/-- Every embedding gives the same local component. -/
theorem isLocalComponent_embedding {b : Gal(K/F) → OverAdeles F T.toGrp} (hb : IsAdelicCocycle F T b)
    (j j' : K →ₐ[F] M) {c : LocalTorusH1 F L T}
    (h : IsLocalComponent F L T p j b c) : IsLocalComponent F L T p j' b c := by
  obtain ⟨τ, rfl⟩ := exists_eq_comp_of_normal j j'
  exact isLocalComponent_comp F L T p hb j τ h

end Local

section Assembled

variable {F : Type} [Field F] [NumberField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))

local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)

open TransferFactor.Global LocalTorusComparison

/-- A local class of `IsAssembled`, read in the coordinates of `IsLocalComponent`. -/
theorem isLocalComponent_of_geometric (v : Places F)
    (emb : K →ₐ[F] AlgebraicClosure (Completion F v)) (b : Γ → OverAdeles F T.toGrp)
    (y : PlaceH1 T v)
    (h : ∃ (w : Cocycle Gal(AlgebraicClosure (Completion F v)/Completion F v)
          (Lie.AffinePoints (localTorus T v).toGrp (AlgebraicClosure (Completion F v))))
        (hw : IsLocallyConstant w.val), lcClass w hw = y ∧
        ∀ σ, w.val σ = geometricComponent T v emb (b (decompositionMonoidHom (Completion F v) emb σ))) :
    IsLocalComponent F (Completion F v) T (placeProjection F v) emb b
      ((classEquiv F (Completion F v) T).symm y) := by
  obtain ⟨w, hw, rfl, he⟩ := h
  let e := (pointEquiv F (Completion F v) T).symm.toMonoidHom
  have hs : ∀ (σ : Gal(AlgebraicClosure (Completion F v)/Completion F v)) a,
      e (σ • a) = σ • e a := fun σ a => by
    apply (pointEquiv F (Completion F v) T).injective
    change pointEquiv F (Completion F v) T ((pointEquiv F (Completion F v) T).symm (σ • a)) =
      pointEquiv F (Completion F v) T (σ • (pointEquiv F (Completion F v) T).symm a)
    rw [pointEquiv_smul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  refine ⟨mapCocycle e hs w, hw.comp e, rfl, fun σ => ?_⟩
  change (pointEquiv F (Completion F v) T).symm (w.val σ) = _
  rw [he]
  exact (pointEquiv F (Completion F v) T).symm_apply_apply _

/-- An assembled family gives a point of the graph, with the local classes read in the
coordinates of the standard embeddings. -/
theorem graph_of_assembled (i : Embeddings F) {y : TorusAdeleH1 F T} {x : ∀ v, PlaceH1 T v}
    (h : IsAssembled T i y x) :
    ((fun v => (classEquiv F (Completion F (.inr v)) T).symm (x (.inr v)) :
        FiniteFamily F T),
      (fun w => (classEquiv F (Completion F (.inl w.1)) T).symm (x (.inl w.1)) :
        RealFamily F T), y) ∈ graph F T := by
  obtain ⟨b, hl, hc, ⟨z, hz, rfl, hzb⟩, hloc⟩ := h
  have hb : IsAdelicCocycle F T b := ⟨hl, hc⟩
  refine graph_of_projection F T hb (fun v => ?_) (fun w => ?_) (fun s => (hzb s).symm)
  · exact isLocalComponent_embedding F _ T _ hb (i (.inr v)) _
      (isLocalComponent_of_geometric T (.inr v) (i (.inr v)) b _ (hloc (.inr v)))
  · exact isLocalComponent_embedding F _ T _ hb (i (.inl w.1)) _
      (isLocalComponent_of_geometric T (.inl w.1) (i (.inl w.1)) b _ (hloc (.inl w.1)))

end Assembled

end Langlands.Stabilization.Elliptic.TorusTransfer
