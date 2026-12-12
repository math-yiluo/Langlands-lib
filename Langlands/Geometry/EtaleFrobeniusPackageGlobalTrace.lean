import Langlands.Geometry.EtaleFrobeniusPackageGlobal
import Langlands.Geometry.LambdaAdicPointGradeTrace

/-! # The global trace of the packaged Frobenius correspondence -/

noncomputable section

universe u wX wC wR

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry CategoryTheory
open _root_.AlgebraicGeometry.ProEtale
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open EtaleDerivedSections EtaleInverseImage EtaleTorsorTrace LambdaAdicRealization
open Langlands.Shimura.Coefficients
open scoped BigOperators CategoryTheory.Functor CategoryTheory.Obj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] boundedConstructibleBraiding

set_option maxHeartbeats 600000 in
/-- The packaged correspondence has the geometric fixed points, and the
  degreewise comparison gives its categorical global trace. -/
def PackageGlobalComparisonStatement
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]
    {𝒪 K : Type u} [CommRing 𝒪] [IsLocalRing 𝒪] [Field K] [Algebra 𝒪 K]
    {A : CoefficientPresentation ℓ 𝒪 K}
    {X : Scheme.{u}} (s : X ⟶ Spec (.of Ω)) [IsProper s]
    {Γ : Type u} [Group Γ] [Fintype Γ] (P : Action X.Etale Γ)
    (hP : IsFiniteGeometricTorsor X P) [IsFinite P.V.hom]
    [HasDerivedCategory.{wX} (ModuleSheaf X 𝒪)]
    [HasDerivedCategory.{wC} (ModuleSheaf P.V.left 𝒪)]
    [HasDerivedCategory.{wR} (ModuleCat.{u} 𝒪)]
    (B : ComparisonData.{u, wX, wC, wR} A (Ω := Ω))
    (S : LisseSystems 𝒪 X) {c₂' : P.V.left ⟶ X} {Fj : X ⟶ X}
    (hc₂' : c₂' ≫ s = P.V.hom ≫ s) (hFjΩ : Fj ≫ s = s)
    (φ : S.obj ⋙ inverseImage Fj 𝒪 ⟶ S.obj)
    (v : S.obj ⋙ inverseImage c₂' 𝒪 ⟶ S.obj ⋙ inverseImage P.V.hom 𝒪) : Prop :=
    letI : IsProper (Over.mk s).hom := ‹IsProper s›
    let XΩ := SeparatedFiniteType.of (Over.mk s)
    letI : IsProper XΩ.base.hom := ‹IsProper s›
    let 𝒦 := (B.realization.realize XΩ).obj S
    let c := packageCorrespondence s P hP hc₂' hFjΩ B.realization S φ v
    letI : IsProper c.c₂.left := by
      change IsProper (c₂' ≫ Fj)
      have : IsProper ((c₂' ≫ Fj) ≫ s) := by
        rw [Category.assoc, hFjΩ, hc₂']
        infer_instance
      exact IsProper.of_comp (c₂' ≫ Fj) s
    let R := (boundedConstructibleLowerShriek ℓ (toPoint XΩ.base)).obj 𝒦
    letI : HasRightDual R := (nonempty_hasRightDual_point ℓ Ω R).some
    Nonempty (c.FixedRationalPoints ≃ fixedPoints s P.V.hom c₂' Fj) ∧
      (∀ i : ℕ,
        let e := (B.cohomologyIso XΩ i).hom.app S
        (extendedLambdaModules A).map (globalOperator P hP i φ v) ≫ e =
          e ≫ (pointGrade ℓ Ω i).map c.globalOperator) ∧
      (∃ N : ℕ,
        (∀ i : ℕ, N ≤ i → Subsingleton (lambdaSpace K (S.obj ⋙ cohomology X 𝒪 i))) ∧
        categoricalTrace c.globalOperator =
          padicAlgClUnitEndRingHom ℓ (point Ω) (A.embedding
            (∑ i ∈ Finset.range N, (-1 : K) ^ i * lambdaTrace K (globalOperator P hP i φ v))))

set_option maxHeartbeats 1600000 in
/-- Dualizability at the point and the cohomology bounds turn the
  degreewise operator comparison into a finite alternating trace formula. -/
theorem packageGlobalComparison
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]
    {𝒪 K : Type u} [CommRing 𝒪] [IsLocalRing 𝒪] [Field K] [Algebra 𝒪 K]
    {A : CoefficientPresentation ℓ 𝒪 K}
    {X : Scheme.{u}} (s : X ⟶ Spec (.of Ω)) [IsProper s]
    {Γ : Type u} [Group Γ] [Fintype Γ] (P : Action X.Etale Γ)
    (hP : IsFiniteGeometricTorsor X P) [IsFinite P.V.hom]
    [HasDerivedCategory.{wX} (ModuleSheaf X 𝒪)]
    [HasDerivedCategory.{wC} (ModuleSheaf P.V.left 𝒪)]
    [HasDerivedCategory.{wR} (ModuleCat.{u} 𝒪)]
    (B : ComparisonData.{u, wX, wC, wR} A (Ω := Ω))
    (S : LisseSystems 𝒪 X) {c₂' : P.V.left ⟶ X} {Fj : X ⟶ X}
    (hc₂' : c₂' ≫ s = P.V.hom ≫ s) (hFjΩ : Fj ≫ s = s)
    (φ : S.obj ⋙ inverseImage Fj 𝒪 ⟶ S.obj)
    (v : S.obj ⋙ inverseImage c₂' 𝒪 ⟶ S.obj ⋙ inverseImage P.V.hom 𝒪) :
    PackageGlobalComparisonStatement s P hP B S hc₂' hFjΩ φ v := by
  have : IsProper (Over.mk s).hom := ‹IsProper s›
  have : IsProper c₂' := by
    have : IsProper (c₂' ≫ s) := by
      rw [hc₂']
      infer_instance
    exact IsProper.of_comp c₂' s
  have : IsProper Fj := by
    have : IsProper (Fj ≫ s) := by
      rw [hFjΩ]
      infer_instance
    exact IsProper.of_comp Fj s
  dsimp only [PackageGlobalComparisonStatement]
  let XΩ := SeparatedFiniteType.of (Over.mk s)
  have : IsProper XΩ.base.hom := ‹IsProper s›
  let 𝒦 := (B.realization.realize XΩ).obj S
  let c := packageCorrespondence s P hP hc₂' hFjΩ B.realization S φ v
  have : IsProper c.c₂.left := inferInstanceAs (IsProper (c₂' ≫ Fj))
  let R := (boundedConstructibleLowerShriek ℓ (toPoint XΩ.base)).obj 𝒦
  let : HasRightDual R := (nonempty_hasRightDual_point ℓ Ω R).some
  refine ⟨⟨packageFixedPointsEquiv s P hP hc₂' hFjΩ _ _⟩,
    packageCohomologyComparison s P hP B S hc₂' hFjΩ φ v, ?_⟩
  obtain ⟨N, hN⟩ := B.eventuallyZero XΩ S
  refine ⟨N, hN, ?_⟩
  exact categoricalTrace_eq_lambdaTrace_range A c.globalOperator N
    (fun i => globalOperator P hP i φ v)
    (fun i => (B.cohomologyIso XΩ i).app S)
    (packageCohomologyComparison s P hP B S hc₂' hFjΩ φ v)
    (B.finiteDimensional XΩ S) (B.cohomologyNegative XΩ S) hN

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
