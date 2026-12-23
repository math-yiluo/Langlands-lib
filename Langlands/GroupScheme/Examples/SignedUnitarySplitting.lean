import Langlands.GroupScheme.Examples.SignedUnitary
import Langlands.GroupScheme.Examples.QuasiSplitUnitaryReductiveProof

/-! Splitting and connected reductivity for the signed unitary group. -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Algebra
open scoped TensorProduct CategoryTheory.MonObj Matrix

namespace Langlands.GroupScheme.SignedUnitary
open QuasiSplitUnitary (scalarConjugation scalarConjugation_involutive tensorSplit
  tensorSplit_scalarConjugation tensorSplit_coefficientMap_fst exchangeUnitaryEquiv scalarMap_fpqc)

variable {d : ℕ} {F E : Type u} [Field F] [Field E] [Algebra F E]

/-- Adjoint with trivial scalar action. -/
def transposeInvolution (R : Type*) [CommRing R] (d : ℕ) :
    Shimura.AlgebraInvolution R (Matrix (Fin d) (Fin d) R) :=
  matrixInvolution (AlgEquiv.refl : R ≃ₐ[R] R) (fun _ => rfl)

section Points
variable [IsQuadraticExtension F E]
  (R : Type u) [CommRing R] [Algebra F R] [Algebra E R] [IsScalarTower F E R]
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Entrywise tensor splitting into two matrices. -/
def matrixSplit {d : ℕ} (c : E ≃ₐ[F] E) (hc : c ≠ AlgEquiv.refl) :
    Matrix (Fin d) (Fin d) (E ⊗[F] R) ≃ₐ[R]
      Matrix (Fin d) (Fin d) R × Matrix (Fin d) (Fin d) R :=
  (tensorSplit R c hc).mapMatrix.trans (Langlands.Shimura.ComplexMatrix.prodAlgEquiv R R d R)

theorem matrixSplit_apply (c : E ≃ₐ[F] E) (hc : c ≠ AlgEquiv.refl)
    (X : Matrix (Fin d) (Fin d) (E ⊗[F] R)) :
    matrixSplit R c hc X =
      (fun i j => (tensorSplit R c hc (X i j)).1, fun i j => (tensorSplit R c hc (X i j)).2) :=
  rfl

/-- The matrix splitting carries the unitary involution to the exchange involution. -/
theorem matrixSplit_involution (c : E ≃ₐ[F] E) (hc : c ≠ AlgEquiv.refl)
    (X : Matrix (Fin d) (Fin d) (E ⊗[F] R)) :
    matrixSplit R c hc
        (matrixInvolution (scalarConjugation R c) (scalarConjugation_involutive R c) X) =
      (transposeInvolution R d).exchange (matrixSplit R c hc X) := by
  rw [matrixSplit_apply, matrixSplit_apply]
  change (fun i j => (tensorSplit R c hc (adjoint (scalarConjugation R c) X i j)).1,
      fun i j => (tensorSplit R c hc (adjoint (scalarConjugation R c) X i j)).2) =
    (adjoint id (fun i j => (tensorSplit R c hc (X i j)).2),
      adjoint id (fun i j => (tensorSplit R c hc (X i j)).1))
  apply Prod.ext <;>
  · ext i j
    simp [adjoint, tensorSplit_scalarConjugation]

/-- The points of `U_d` over an `E`-algebra are `GL_d`, through the first factor. -/
def pointsSplitting (c : E ≃ₐ[F] E) (hc : c ≠ AlgEquiv.refl) :
    matrixPoints R d c ≃* GL (Fin d) R :=
  (Langlands.Shimura.AlgebraInvolution.unitaryEquiv
      (matrixInvolution (scalarConjugation R c) (scalarConjugation_involutive R c))
      (transposeInvolution R d).exchange (matrixSplit R c hc)
      (matrixSplit_involution R c hc)).trans
    (exchangeUnitaryEquiv (transposeInvolution R d))

/-- The splitting is the first coordinate of `E ⊗[F] R ≃ R × R`, entrywise. -/
theorem pointsSplitting_val (c : E ≃ₐ[F] E) (hc : c ≠ AlgEquiv.refl) (g : matrixPoints R d c) :
    ((pointsSplitting R c hc g : GL (Fin d) R) : Matrix (Fin d) (Fin d) R) =
      (g.val : Matrix (Fin d) (Fin d) (E ⊗[F] R)).map (fun x => (tensorSplit R c hc x).1) :=
  rfl

/-- The second coordinate is the signed adjoint of the inverse of the first. -/
theorem pointsSplitting_symm_val (c : E ≃ₐ[F] E) (hc : c ≠ AlgEquiv.refl)
    (h : GL (Fin d) R) (i j : Fin d) :
    (((pointsSplitting R c hc).symm h).val : Matrix (Fin d) (Fin d) (E ⊗[F] R)) i j =
      (tensorSplit R c hc).symm ((h : Matrix (Fin d) (Fin d) R) i j,
        adjoint id ((h⁻¹ : GL (Fin d) R) : Matrix (Fin d) (Fin d) R) i j) := rfl

end Points

section Scheme
open Langlands.Shimura.AlgebraInvolution.SchemeModel
attribute [local instance] sectionsSAlgebra sectionsScalarTower

variable [IsQuadraticExtension F E] {κ : Type u} [Fintype κ]
  (b : Module.Basis κ F (Matrix (Fin d) (Fin d) E)) (c : E ≃ₐ[F] E) (hc : c ≠ AlgEquiv.refl)

/-- The base change of `U_d` along `Spec E ⟶ Spec F`. -/
abbrev baseChangeGroupScheme : Langlands.GroupScheme (Spec (CommRingCat.of E)) :=
  (GroupScheme.baseChange (Spec.map (CommRingCat.ofHom (algebraMap F E)))).obj
    (groupScheme b c)

/-- Points of the base change over an `E`-scheme `T` are `GL_d(Γ(T, ⊤))`. -/
def basePointsEquiv (T : Over (Spec (CommRingCat.of E))) :
    (T ⟶ (baseChangeGroupScheme b c).X) ≃* GL (Fin d) Γ(T.left, ⊤) :=
  (GroupScheme.baseChangePointsEquiv (scalarBaseMap F E) (groupScheme b c) T).trans
    ((pointsEquiv b c ((Over.map (scalarBaseMap F E)).obj T)).trans
      (pointsSplitting (restrictedSections F E T) c hc))

/-- Entrywise formula: first coordinate of the splitting of the `E ⊗[F] Γ(T, ⊤)` matrix. -/
theorem basePointsEquiv_apply (T : Over (Spec (CommRingCat.of E)))
    (x : T ⟶ (baseChangeGroupScheme b c).X) (i j : Fin d) :
    (basePointsEquiv b c hc T x : Matrix (Fin d) (Fin d) Γ(T.left, ⊤)) i j =
      (tensorSplit (restrictedSections F E T) c hc
        (((pointsEquiv b c ((Over.map (scalarBaseMap F E)).obj T)
          (GroupScheme.baseChangePointsEquiv (scalarBaseMap F E) (groupScheme b c) T x)).val :
            Matrix (Fin d) (Fin d) (E ⊗[F] restrictedSections F E T)) i j)).1 :=
  rfl

/-- The `GL_d` description of points is natural in the `E`-scheme. -/
theorem basePointsEquiv_naturality {T T' : Over (Spec (CommRingCat.of E))} (a : T' ⟶ T)
    (x : T ⟶ (baseChangeGroupScheme b c).X) :
    basePointsEquiv b c hc T' (a ≫ x) =
      Matrix.GeneralLinearGroup.map a.left.appTop.hom (basePointsEquiv b c hc T x) := by
  apply Units.ext
  ext i j
  rw [basePointsEquiv_apply]
  change _ = a.left.appTop ((basePointsEquiv b c hc T x : Matrix (Fin d) (Fin d) _) i j)
  rw [basePointsEquiv_apply, GroupScheme.baseChangePointsEquiv_naturality,
    pointsEquiv_naturality, Matrix.map_apply]
  have key := tensorSplit_coefficientMap_fst (R := restrictedSections F E T)
    (S := restrictedSections F E T') c hc
    ((algΓ (CommRingCat.of F)).map ((Over.map (scalarBaseMap F E)).map a)).unop.hom
    (fun e => ((algΓ (CommRingCat.of E)).map a).unop.hom.commutes e)
  exact key _

/-- The splitting isomorphism `G_E ≅ GL_d` over `Spec E`, induced on every
test scheme by projecting to the first matrix of the tensor splitting. -/
def splittingIso :
    baseChangeGroupScheme b c ≅ GeneralLinear.groupScheme (Fin d) (CommRingCat.of E) :=
  isoOfPointModels (fun T => GL (Fin d) Γ(T.left, ⊤))
    (fun a => Matrix.GeneralLinearGroup.map a.left.appTop.hom)
    (basePointsEquiv b c hc) (GeneralLinear.pointsEquiv (Fin d) (CommRingCat.of E))
    (basePointsEquiv_naturality b c hc)
    (fun {_ _} a y => GeneralLinear.pointsEquiv_naturality a y)

/-- On points, the splitting isomorphism is `basePointsEquiv`. -/
theorem splittingIso_hom_points (T : Over (Spec (CommRingCat.of E)))
    (x : T ⟶ (baseChangeGroupScheme b c).X) :
    GeneralLinear.pointsEquiv (Fin d) (CommRingCat.of E) T
        (x ≫ (splittingIso b c hc).hom.hom.hom) = basePointsEquiv b c hc T x :=
  isoOfPointModels_hom _ _ _ _ (basePointsEquiv_naturality b c hc)
    (fun {_ _} a y => GeneralLinear.pointsEquiv_naturality a y) T x

/-- On points, the inverse splitting isomorphism is the inverse of `basePointsEquiv`. -/
theorem splittingIso_inv_points (T : Over (Spec (CommRingCat.of E)))
    (y : T ⟶ (GeneralLinear.groupScheme (Fin d) (CommRingCat.of E)).X) :
    basePointsEquiv b c hc T (y ≫ (splittingIso b c hc).inv.hom.hom) =
      GeneralLinear.pointsEquiv (Fin d) (CommRingCat.of E) T y :=
  isoOfPointModels_inv _ _ _ _ (basePointsEquiv_naturality b c hc)
    (fun {_ _} a y => GeneralLinear.pointsEquiv_naturality a y) T y

/-- The inverse splitting applied to a matrix of global sections. -/
theorem splittingIso_inv_matrix (T : Over (Spec (CommRingCat.of E)))
    (M : GL (Fin d) Γ(T.left, ⊤)) :
    (GeneralLinear.pointsEquiv (Fin d) (CommRingCat.of E) T).symm M ≫
      (splittingIso b c hc).inv.hom.hom = (basePointsEquiv b c hc T).symm M := by
  apply (basePointsEquiv b c hc T).injective
  rw [splittingIso_inv_points, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

end Scheme

section Descent
variable [IsQuadraticExtension F E]
variable {κ : Type u} [Fintype κ] (b : Module.Basis κ F (Matrix (Fin d) (Fin d) E))
  (c : E ≃ₐ[F] E) (hc : c ≠ AlgEquiv.refl)

include hc in
/-- `U_d` is smooth: its base change to `E` is `GL_d`, and smoothness descends. -/
theorem smooth_groupScheme : Smooth (groupScheme b c).X.hom := by
  have hE : Smooth (baseChangeGroupScheme b c).X.hom :=
    GroupScheme.smooth_of_over_iso ((Grp.forget _).mapIso (splittingIso b c hc))
      (GeneralLinear.smoothStatement (Fin d) (CommRingCat.of E))
  obtain ⟨h1, h2, h3⟩ := scalarMap_fpqc (F := F) (E := E)
  exact MorphismProperty.of_pullback_snd_of_descendsAlong
    (P := @Smooth) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (f := (groupScheme b c).X.hom) (g := Spec.map (CommRingCat.ofHom (algebraMap F E)))
    ⟨⟨h1, h2⟩, h3⟩ hE

/-- `U_d` is affine over `Spec F`. -/
theorem isAffineHom_groupScheme : IsAffineHom (groupScheme b c).X.hom :=
  isAffineHom_of_isAffine _

include hc in
/-- `U_d` is connected: its base change to `E` is the connected scheme `GL_d`, which maps
onto it. -/
theorem connectedSpace_groupScheme : ConnectedSpace (groupScheme b c).X.left := by
  have hE : ConnectedSpace (baseChangeGroupScheme b c).X.left := by
    have := isIso_left_of_iso (splittingIso b c hc)
    let φ := Scheme.homeoOfIso (asIso (splittingIso b c hc).hom.hom.hom.left)
    exact φ.symm.surjective.connectedSpace φ.symm.continuous
  have : Surjective (Spec.map (CommRingCat.ofHom (algebraMap F E))) :=
    (scalarMap_fpqc (F := F) (E := E)).1
  have hs : Surjective
      (pullback.fst (groupScheme b c).X.hom (Spec.map (CommRingCat.ofHom (algebraMap F E)))) :=
    inferInstance
  have : ConnectedSpace ↥(pullback (groupScheme b c).X.hom
      (Spec.map (CommRingCat.ofHom (algebraMap F E))) : Scheme.{u}) := hE
  exact hs.surj.connectedSpace (pullback.fst (groupScheme b c).X.hom
    (Spec.map (CommRingCat.ofHom (algebraMap F E)))).continuous

include hc in
/-- The geometric unipotent radical of `U_d` is trivial: `F → F̄` factors through `E`, so the
geometric base change is the base change of `GL_d` from `E` to `F̄`. -/
theorem hasTrivialGeometricUnipotentRadical_groupScheme :
    HasTrivialUnipotentRadical
      ((GroupScheme.baseChange (toAlgebraicClosure F)).obj (groupScheme b c)) := by
  have : Module.Finite F E :=
    Module.finite_of_finrank_eq_succ (Algebra.IsQuadraticExtension.finrank_eq_two F E)
  let embedding : E →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let ψ : Spec (CommRingCat.of (AlgebraicClosure F)) ⟶ Spec (CommRingCat.of E) :=
    Spec.map (CommRingCat.ofHom embedding.toRingHom)
  have hψ : toAlgebraicClosure F = ψ ≫ Spec.map (CommRingCat.ofHom (algebraMap F E)) := by
    rw [toAlgebraicClosure, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
      (RingHom.ext fun x => (embedding.commutes x).symm)
  rw [hψ]
  exact HasTrivialUnipotentRadical.of_iso
    ((Functor.mapGrpNatIso (Over.pullbackComp ψ (Spec.map (CommRingCat.ofHom (algebraMap F E))))).app
        (groupScheme b c) ≪≫ Functor.mapGrpCompIso.app (groupScheme b c) ≪≫
      (GroupScheme.baseChange ψ).mapIso (splittingIso b c hc) ≪≫
      GeneralLinear.baseChangeIso (Fin d) ψ)
    (hasTrivialUnipotentRadical_generalLinear (AlgebraicClosure F) (Fin d))

include hc in
theorem isConnectedReductive : IsConnectedReductive (groupScheme b c) := by
  exact ⟨smooth_groupScheme b c hc, isAffineHom_groupScheme b c,
    connectedSpace_groupScheme b c hc, hasTrivialGeometricUnipotentRadical_groupScheme b c hc⟩

end Descent
end Langlands.GroupScheme.SignedUnitary
