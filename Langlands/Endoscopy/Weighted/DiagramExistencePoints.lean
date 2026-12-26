import Langlands.Endoscopy.Weighted.DiagramGeometricClassProof
import Langlands.Endoscopy.TransferFactor.ChoiceCentralizerProof
import Langlands.GroupScheme.SchemeActionRationalPoints
import Langlands.GroupScheme.Absolute.RationalSubgroupContainment
import Langlands.GroupScheme.SubgroupFunctor.FpqcDescent
import Langlands.GroupScheme.BaseChangeReflection
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # Geometric points of base-changed group schemes -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme

universe u

namespace DiagramExistence

section Group

variable {M : Type*} [Group M]

/-- Two elements inducing the same conjugation on `x'` give a product fixing
the common image. -/
theorem conj_twist_eq {A B x x' : M} (hA : A * x' * A⁻¹ = x) (hB : B * x' * B⁻¹ = x) :
    B * A⁻¹ * x * A * B⁻¹ = x := by
  calc B * A⁻¹ * x * A * B⁻¹ = B * x' * B⁻¹ := by rw [← hA]; group
    _ = x := hB

/-- Conjugation by a product with a central factor. -/
theorem conj_central_mul {z y : M} (hz : ∀ v, z * v = v * z) (v : M) :
    (z * y) * v * (z * y)⁻¹ = y * v * y⁻¹ := by
  rw [mul_inv_rev]
  calc z * y * v * (y⁻¹ * z⁻¹) = z * (y * v * y⁻¹) * z⁻¹ := by group
    _ = (y * v * y⁻¹) * z * z⁻¹ := by rw [hz]
    _ = y * v * y⁻¹ := by group

variable {Γ : Type*} [Group Γ] [MulDistribMulAction Γ M]

/-- The Galois conjugate of a central element is central. -/
theorem smul_central {z : M} (hz : ∀ v, z * v = v * z) (σ : Γ) (v : M) :
    (σ • z) * v = v * (σ • z) := by
  have h := congrArg (fun p => σ • p) (hz (σ⁻¹ • v))
  simp only [smul_mul', smul_inv_smul] at h
  exact h

/-- The inverse of a central element is central. -/
theorem inv_central {z : M} (hz : ∀ v, z * v = v * z) (w : M) :
    z⁻¹ * w = w * z⁻¹ := by
  calc z⁻¹ * w = z⁻¹ * (w * z) * z⁻¹ := by group
    _ = z⁻¹ * (z * w) * z⁻¹ := by rw [hz]
    _ = w * z⁻¹ := by group

/-- A central factor does not change the conjugation by a twisting element. -/
theorem conj_twist_central {z y : M} (hz : ∀ v, z * v = v * z) (σ : Γ) (v : M) :
    (z * y) * (σ • (z * y))⁻¹ * v * ((z * y) * (σ • (z * y))⁻¹)⁻¹ =
      y * (σ • y)⁻¹ * v * (y * (σ • y)⁻¹)⁻¹ := by
  have hσi := inv_central (smul_central hz σ)
  rw [smul_mul', mul_inv_rev, mul_assoc z, conj_central_mul hz]
  have e : y * ((σ • y)⁻¹ * (σ • z)⁻¹) = (σ • z)⁻¹ * (y * (σ • y)⁻¹) := by
    rw [← mul_assoc, ← hσi]
  rw [e, conj_central_mul hσi]

end Group

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F K)

/-- Over an algebraically closed field, homomorphisms out of the base change of
a smooth group are determined by their action on geometric points. -/
theorem hom_ext_of_points [IsAlgClosed K] {X Y : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth X.X.hom] [IsAffineHom Y.X.hom] {φ ψ : (𝔹).obj X ⟶ (𝔹).obj Y}
    (h : ∀ x, diagramExtensionPoints (G := X) (H := Y) φ x =
      diagramExtensionPoints (G := X) (H := Y) ψ x) : φ = ψ := by
  have : Smooth ((𝔹).obj X).X.hom :=
    inferInstanceAs (Smooth (Limits.pullback.snd X.X.hom (algebraBaseMap F K)))
  have : IsReduced ((𝔹).obj X).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _
      ((𝔹).obj X).X.hom
  have : IsAffineHom ((𝔹).obj Y).X.hom :=
    inferInstanceAs (IsAffineHom (Limits.pullback.snd Y.X.hom (algebraBaseMap F K)))
  apply Grp.hom_ext
  apply hom_ext_rationalPoints
  intro z
  apply (TransferFactor.basePoints F K Y).injective
  rw [DiagramGeometricClassProof.basePoints_comp, DiagramGeometricClassProof.basePoints_comp, h]

/-- Geometric points of an inner automorphism of a base change. -/
theorem diagramExtensionPoints_innerIso {G : GroupScheme (Spec (CommRingCat.of F))}
    (m x : G.affinePoints (CommAlgCat.of F K)) :
    diagramExtensionPoints (G := G) (H := G)
        (((𝔹).obj G).innerIso ((TransferFactor.basePoints F K G).symm m)).hom x =
      m * x * m⁻¹ := by
  rw [DiagramGeometricClassProof.diagramExtensionPoints_apply,
    TransferFactor.basePoints_comp_innerIso, MulEquiv.apply_symm_apply,
    MulEquiv.apply_symm_apply]

/-- Containment of the images of two homomorphisms into `G` follows from the
containment of their geometric points, when the source of the first is smooth
and the second is a closed subgroup. -/
theorem range_le_of_points [IsAlgClosed K] {G A C : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth A.X.hom] (i : A ⟶ G) (j : C ⟶ G) (hj : IsClosedSubgroup j)
    (h : ∀ x, ∃ y, C.affinePointsTarget j (CommAlgCat.of F K) y =
      A.affinePointsTarget i (CommAlgCat.of F K) x) :
    SubgroupFunctor.range i ≤ SubgroupFunctor.range j := by
  obtain ⟨hsurj, hflat, hqc⟩ := fieldExtension_fpqc F K
  have : IsClosedImmersion j.hom.hom.left := hj
  have : Mono j.hom.hom := Over.mono_of_mono_left _
  have : Smooth ((𝔹).obj A).X.hom :=
    inferInstanceAs (Smooth (Limits.pullback.snd A.X.hom (algebraBaseMap F K)))
  have : IsReduced ((𝔹).obj A).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _
      ((𝔹).obj A).X.hom
  apply SubgroupFunctor.le_range_of_baseChange_le (algebraBaseMap F K) j
  rw [← SubgroupFunctor.range_baseChangeHom, ← SubgroupFunctor.range_baseChangeHom]
  apply SubgroupFunctor.range_le_of_algClosed_points (hj.baseChange _)
  intro p hp
  obtain ⟨q, rfl⟩ := SubgroupFunctor.mem_range.mp hp
  obtain ⟨y, hy⟩ := h (TransferFactor.basePoints F K A q)
  refine SubgroupFunctor.mem_range.mpr ⟨(TransferFactor.basePoints F K C).symm y, ?_⟩
  apply (TransferFactor.basePoints F K G).injective
  rw [TransferFactor.basePoints_comp_baseChange, MulEquiv.apply_symm_apply, hy,
    TransferFactor.basePoints_comp_baseChange]

end DiagramExistence

end Langlands.Endoscopy.Weighted
