import Langlands.Endoscopy.LieKernel.NonstandardChangeGamma
import Langlands.Endoscopy.LieKernel.ChangeAdjoint

/-! # Transport of stable toral classes by a change of Fourier pairing -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel.NonstandardChangeTransport

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis Nonstandard Opposite
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances
open scoped _root_.Matrix

set_option backward.isDefEq.respectTransparency false

section Group

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (K : Type) [Field K] [Algebra F K]

/-- The coefficient extension of an endomorphism of the rational Lie algebra, in the
natural finite coordinates. -/
def extend (τ : Space G →ₗ[F] Space G) :
    Additive (lieKernel G K) →ₗ[K] Additive (lieKernel G K) :=
  let e : Additive (lieKernel G K) ≃ₗ[K] (Fin (Module.finrank F (Space G)) → K) :=
    (Lie.finiteCoordinates G).equiv (.of (CommRingCat.of F) K)
  e.symm.toLinearMap ∘ₗ
    Matrix.mulVecLin ((ChangeAdjoint.coordMatrix (Lie.finiteCoordinates G) τ).map
      (algebraMap F K)) ∘ₗ e.toLinearMap

theorem extend_coords (τ : Space G →ₗ[F] Space G) (y : Additive (lieKernel G K)) :
    (Lie.finiteCoordinates G).equiv (.of (CommRingCat.of F) K) (extend K τ y) =
      (ChangeAdjoint.coordMatrix (Lie.finiteCoordinates G) τ).map (algebraMap F K) *ᵥ
        (Lie.finiteCoordinates G).equiv (.of (CommRingCat.of F) K) y := by
  simp [extend]

/-- The extension agrees with the original map on extended rational vectors. -/
theorem extend_ext (τ : Space G →ₗ[F] Space G) (V : Space G) :
    extend K τ (lieKernelMapLinear G (Algebra.ofId F K) V) =
      lieKernelMapLinear G (Algebra.ofId F K) (τ V) := by
  apply ((Lie.finiteCoordinates G).equiv (.of (CommRingCat.of F) K)).injective
  rw [extend_coords, ChangeAdjoint.equiv_lieKernelMapLinear, ChangeAdjoint.equiv_lieKernelMapLinear,
    ChangeAdjoint.baseEquiv_apply, ChangeAdjoint.algebraMap_comp_mulVec]

/-- For a connected reductive group over a local field, the extension of an endomorphism
commuting with the rational adjoint action commutes with the adjoint action of all points
with coefficients in `K`. -/
theorem extend_adjoint [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (hG : IsConnectedReductive G) {τ : Space G →ₗ[F] Space G}
    (hτ : ∀ (g : rationalPoints G) x, τ (g • x) = g • τ x) (g : Lie.AffinePoints G K)
    (y : Additive (lieKernel G K)) :
    adjoint G K g (extend K τ y) = extend K τ (adjoint G K g y) := by
  obtain ⟨hred, hD⟩ := ChangeAdjoint.reduced_dense hG
  apply ((Lie.finiteCoordinates G).equiv (.of (CommRingCat.of F) K)).injective
  rw [ChangeAdjoint.equiv_adjoint, extend_coords, extend_coords, ChangeAdjoint.equiv_adjoint,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  ext i j
  have h := ChangeAdjoint.affineMatrix_comm (c := Lie.finiteCoordinates G) hD hτ
    (.of (CommRingCat.of F) K) g (Pi.single j 1)
  have hs : (algebraMap (CommRingCat.of F) K ∘ Pi.single j (1 : F)) = Pi.single j 1 := by
    funext k
    by_cases hk : k = j
    · subst hk
      simp
    · simp [hk]
  rw [hs, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h
  have := congrFun h i
  simpa [Matrix.mulVec_single] using this

end Group

section Classes

variable {F K : Type} [Field F] [Field K] [Algebra F K] {D : DiagramPinned F K}

/-- Membership in a stable toral class is conjugacy into the pinned torus. -/
theorem mem_class_iff {X : ToralPoint D.datum K} {Y : D.lie} :
    Y ∈ stableToralClass D.pin X ↔ ∃ g, AtTorus D g Y X := by
  constructor
  · rintro ⟨t, ht, g, hg⟩
    refine ⟨g, ?_⟩
    change adjoint D.group K g (lieKernelMapLinear D.group (Algebra.ofId F K) Y) =
      DiagramLieCoverTorus.vec D.pin X
    rw [DiagramLieCoverTorus.vec_eq D.pin ht]
    exact hg
  · rintro ⟨g, hg⟩
    exact ⟨DiagramLieCoverTorus.tangent D.pin X, DiagramLieCoverTorus.coord_tangent D.pin X, g, hg⟩

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- A change of Fourier pairing carries a stable toral class into the stable toral class of
the transported point of one of its members. -/
theorem class_transport (hG : IsConnectedReductive D.group) {τ : Space D.group →ₗ[F] Space D.group}
    (hτ : ∀ (g : rationalPoints D.group) x, τ (g • x) = g • τ x)
    {X X'' : ToralPoint D.datum K} {x₀ : D.lie} {g₀ : Lie.AffinePoints D.group K}
    (h₀ : AtTorus D g₀ x₀ X) (h₀' : AtTorus D g₀ (τ x₀) X'') {x : D.lie}
    (hx : x ∈ stableToralClass D.pin X) : τ x ∈ stableToralClass D.pin X'' := by
  obtain ⟨g, hg⟩ := mem_class_iff.mp hx
  refine mem_class_iff.mpr ⟨g, ?_⟩
  have hvec : extend K τ (DiagramLieCoverTorus.vec D.pin X) = DiagramLieCoverTorus.vec D.pin X'' := by
    have h1 : AtTorus D g₀ (τ x₀) X'' := h₀'
    change adjoint D.group K g₀ (lieKernelMapLinear D.group (Algebra.ofId F K) (τ x₀)) = _ at h1
    rw [← h1, ← extend_ext, extend_adjoint K hG hτ]
    congr 1
    exact h₀.symm
  change adjoint D.group K g (lieKernelMapLinear D.group (Algebra.ofId F K) (τ x)) = _
  rw [← extend_ext, extend_adjoint K hG hτ, ← hvec]
  congr 1

end Classes

end Langlands.Endoscopy.LieKernel.NonstandardChangeTransport
