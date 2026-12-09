import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceModuleDirectImageComparison
import StacksFrontier.AlgebraicGeometry.ProjBaseChange.IsIso

/-! # The standard affine cover of relative projective space and its complex points -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace Langlands.Cohomology.ArtinComparison

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The standard open `D₊(xᵢ)` of `ℙⁿ_S`: the preimage of the standard open `D₊(xᵢ)` of the
integral model `ℙⁿ_ℤ` under the base-change projection `ℙⁿ_S ⟶ ℙⁿ_ℤ`. -/
def projectiveSpaceStandardOpen (n : ℕ) (S : Scheme.{u}) (i : Fin (n + 1)) :
    (projectiveSpaceOver n S).Opens :=
  projectiveSpaceOver.toIntegralAtUniverse n S ⁻¹ᵁ
    Proj.basicOpen (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading (ULift.{u} ℤ) n)
      (MvPolynomial.X i)

/-- The standard opens cover `ℙⁿ_S`. -/
theorem iSup_projectiveSpaceStandardOpen (n : ℕ) (S : Scheme.{u}) :
    ⨆ i, projectiveSpaceStandardOpen n S i = ⊤ :=
  Scheme.Hom.iSup_preimage_eq_top _
    (Stacks.AlgebraicGeometry.ProjPolyChart.iSup_basicOpen_X_eq_top (ULift.{u} ℤ) n)

set_option backward.isDefEq.respectTransparency.types false in
/-- Over an affine base, the projection `ℙⁿ_S ⟶ ℙⁿ_ℤ` is affine, being a base change of
`S ⟶ Spec ℤ`. -/
instance isAffineHom_toIntegralAtUniverse (n : ℕ) (S : Scheme.{u}) [IsAffine S] :
    IsAffineHom (projectiveSpaceOver.toIntegralAtUniverse n S) :=
  MorphismProperty.pullback_snd _ _ (inferInstance : IsAffineHom (terminal.from S))

/-- Over an affine base, each standard open of `ℙⁿ_S` is affine. -/
theorem isAffineOpen_projectiveSpaceStandardOpen (n : ℕ) (S : Scheme.{u}) [IsAffine S]
    (i : Fin (n + 1)) : IsAffineOpen (projectiveSpaceStandardOpen n S i) :=
  @IsAffineOpen.preimage _ _ _
    (Proj.isAffineOpen_basicOpen _ _ (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one _ n i)
      Nat.one_pos) (projectiveSpaceOver.toIntegralAtUniverse n S)
    (isAffineHom_toIntegralAtUniverse n S)

/-- Over an affine base, `ℙⁿ_S` is separated. -/
instance isSeparated_projectiveSpaceOver (n : ℕ) (S : Scheme.{u}) [IsAffine S] :
    (projectiveSpaceOver n S).IsSeparated := by
  have := isProper_projectiveSpaceOver n S
  constructor
  rw [← terminal.comp_from (projectiveSpaceOver n S ↘ S)]
  infer_instance

/-- Over an affine base, every nonempty finite intersection of standard opens of `ℙⁿ_S` is
affine. -/
theorem isAffineOpen_iInf_projectiveSpaceStandardOpen (n : ℕ) (S : Scheme.{u}) [IsAffine S]
    {J : Type*} [Finite J] [Nonempty J] (g : J → Fin (n + 1)) :
    IsAffineOpen (⨅ j, projectiveSpaceStandardOpen n S (g j)) :=
  IsAffineOpen.iInf fun j => isAffineOpen_projectiveSpaceStandardOpen n S (g j)

/-- The complex points of a finite intersection of Zariski opens are the intersection of their
complex points. -/
theorem complexZariskiOpen_iInf (X : Over (Spec (.of ℂ))) {J : Type*} [Finite J]
    (V : J → X.left.Opens) :
    complexZariskiOpen X (⨅ j, V j) = ⨅ j, complexZariskiOpen X (V j) := by
  apply SetLike.coe_injective
  rw [Opens.coe_iInf]
  ext x
  change complexPointToScheme X x ∈ ((⨅ j, V j : X.left.Opens) : Set X.left) ↔ _
  rw [Opens.coe_iInf]
  simp only [Set.mem_iInter]
  rfl

/-- The complex points of the standard open `D₊(xᵢ)` of `ℙⁿ_Y`. -/
def complexProjectiveSpaceStandardOpen (n : ℕ) (Y : Over (Spec (.of ℂ))) (i : Fin (n + 1)) :
    Opens (complexPoints (complexProjectiveSpace n Y)) :=
  complexZariskiOpen (complexProjectiveSpace n Y) (projectiveSpaceStandardOpen n Y.left i)

/-- The complex points of the standard opens cover the complex points of `ℙⁿ_Y`. -/
theorem iSup_complexProjectiveSpaceStandardOpen (n : ℕ) (Y : Over (Spec (.of ℂ))) :
    ⨆ i, complexProjectiveSpaceStandardOpen n Y i = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have hx : complexPointToScheme (complexProjectiveSpace n Y) x ∈
      (⨆ i, projectiveSpaceStandardOpen n Y.left i) := by
    rw [iSup_projectiveSpaceStandardOpen]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
  exact Opens.mem_iSup.2 ⟨i, hi⟩

end Langlands.Cohomology.ArtinComparison
