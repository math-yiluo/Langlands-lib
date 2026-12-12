import Langlands.Geometry.LambdaAdicPointGradeTrace

/-! # The trace of realized coefficients on a geometric point -/

noncomputable section

universe u wX wC wR

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open _root_.AlgebraicGeometry.ProEtale
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open EtaleDerivedSections EtaleInverseImage LambdaAdicRealization
open Langlands.Shimura.Coefficients
open scoped BigOperators CategoryTheory.Functor CategoryTheory.Obj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] boundedConstructibleBraiding

noncomputable local instance (priority := 30000) stalkDerived {X : Scheme.{u}}
    (R : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    [CategoryTheory.MonObj R] [CategoryTheory.IsCommMonObj R] :
    HasDerivedCategory.{u + 1}
      (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) R) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2} _

variable {Ω : Type u} [Field Ω] {ℓ : ℕ} [Fact ℓ.Prime]
  [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]

/-- The pro-étale stalk functor is ordinary pullback to the point followed by its grade. -/
def proEtaleStalkGradeIso {X : Over (Spec (.of Ω))}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (x : RationalPoint X) (i : ℤ) : proEtaleStalk ℓ x.left i ≅
      boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ x ⋙ pointGrade ℓ Ω i :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (boundedConstructibleUpperStarCompatibility (Profinite.padicAlgClRingObj ℓ) ℓ x).symm _ ≪≫
    Functor.associator _ _ _

/-- Taking the stalk at the identity of the point computes the point grade itself. -/
def proEtaleStalkIdIso (i : ℤ) : proEtaleStalk ℓ (𝟙 (Spec (.of Ω))) i ≅ pointGrade ℓ Ω i :=
  proEtaleStalkGradeIso (𝟙 (point Ω)) i ≪≫ Functor.isoWhiskerRight
    (boundedConstructibleUpperStarId (Profinite.padicAlgClRingObj ℓ) ℓ (point Ω)) _ ≪≫
    Functor.leftUnitor _

variable {𝒪 K : Type u} [CommRing 𝒪] [IsLocalRing 𝒪] [Field K] [Algebra 𝒪 K]
  {A : CoefficientPresentation ℓ 𝒪 K}

set_option maxHeartbeats 600000 in
/-- On the separably closed point the trace on realized lisse coefficients agrees
with the scalar extension of the λ-adic trace on their sections. -/
def RealizedPointCoefficientTraceStatement [IsSepClosed Ω]
    (B : ComparisonData.{u, wX, wC, wR} A (Ω := Ω))
    (S : LisseSystems 𝒪 (Spec (.of Ω))) (a : S ⟶ S) : Prop :=
  let X := SeparatedFiniteType.of (point Ω)
  let Q := (B.realization.realize X).obj S
  letI : HasRightDual Q := (nonempty_hasRightDual_point ℓ Ω Q).some
  categoricalTrace ((B.realization.realize X).map a) =
    padicAlgClUnitEndRingHom ℓ (point Ω)
      (A.embedding (lambdaTrace K (Functor.whiskerRight a.hom (sections (Spec (.of Ω)) 𝒪))))

set_option maxHeartbeats 1300000 in
/-- Apply the graded-point trace identity in degree zero and transport the degree-zero
trace along the comparison for the identity stalk. -/
theorem realizedPointCoefficientTrace [IsSepClosed Ω]
    (B : ComparisonData.{u, wX, wC, wR} A (Ω := Ω))
    (S : LisseSystems 𝒪 (Spec (.of Ω))) (a : S ⟶ S) :
    RealizedPointCoefficientTraceStatement B S a := by
  let X := SeparatedFiniteType.of (point Ω)
  have : IsProper X.base.hom := inferInstanceAs (IsProper (𝟙 (Spec (.of Ω))))
  let D : LisseSystems 𝒪 (Spec (.of Ω)) ⥤
      Dᵇc((point Ω).left)⟦Profinite.padicAlgClRingObj ℓ⟧ := B.realization.realize X
  let Q := D.obj S
  let : HasRightDual Q := (nonempty_hasRightDual_point ℓ Ω Q).some
  let z := 𝟙 (Spec (.of Ω))
  let V := S.obj ⋙ sections (Spec (.of Ω)) 𝒪
  let v : V ⟶ V := Functor.whiskerRight a.hom (sections (Spec (.of Ω)) 𝒪)
  let eV : S.obj ⋙ cohomology (Spec (.of Ω)) 𝒪 0 ≅ V :=
    Functor.isoWhiskerLeft S.obj (cohomologyZeroIso (Spec (.of Ω)) 𝒪)
  have : FiniteDimensional K (lambdaSpace K (S.obj ⋙ cohomology (Spec (.of Ω)) 𝒪 0)) :=
    B.finiteDimensional X S 0
  let eK : lambdaSpace K (S.obj ⋙ cohomology (Spec (.of Ω)) 𝒪 0) ≃ₗ[K] lambdaSpace K V :=
    (lim.mapIso eV).toLinearEquiv.baseChange 𝒪 K
  have : FiniteDimensional K (lambdaSpace K V) := Module.Finite.equiv eK
  let eI : sections (Spec (.of Ω)) 𝒪 ≅ inverseImage z 𝒪 ⋙ sections (Spec (.of Ω)) 𝒪 :=
    (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight (inverseImageId 𝒪 (Spec (.of Ω))).symm _
  let eS : (extendedLambdaModules A).obj V ≅ (etaleStalk A z).obj S :=
    (extendedLambdaModules A).mapIso (Functor.isoWhiskerLeft S.obj eI)
  let eP := proEtaleStalkIdIso (ℓ := ℓ) (Ω := Ω)
  let e := eS ≪≫ (B.stalkIso X z).app S ≪≫ (eP 0).app Q
  have hzero (i : ℤ) (hi : i ≠ 0) : IsZero ((pointGrade ℓ Ω i).obj Q) :=
    (B.stalkOffZero X z i hi S).of_iso ((eP i).app Q).symm
  have hcomp : (extendedLambdaModules A).map v ≫ e.hom =
      e.hom ≫ (pointGrade ℓ Ω 0).map (D.map a) := by
    have hB := (B.stalkIso X z).hom.naturality a
    change (etaleStalk A z).map a ≫ (B.stalkIso X z).hom.app S =
      (B.stalkIso X z).hom.app S ≫ (proEtaleStalk ℓ z 0).map (D.map a) at hB
    have hS : (extendedLambdaModules A).map v ≫ eS.hom = eS.hom ≫ (etaleStalk A z).map a := by
      change (extendedLambdaModules A).map v ≫
          (extendedLambdaModules A).map (Functor.whiskerLeft S.obj eI.hom) =
        (extendedLambdaModules A).map (Functor.whiskerLeft S.obj eI.hom) ≫
          (extendedLambdaModules A).map (Functor.whiskerRight a.hom _)
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1
      apply NatTrans.ext
      funext n
      exact eI.hom.naturality (a.hom.app n)
    simp only [e, Iso.trans_hom, Iso.app_hom, Category.assoc]
    rw [← (eP 0).hom.naturality, ← reassoc_of% hB, reassoc_of% hS]
  have hfinite (i : ℤ) : FiniteDimensional (PadicAlgCl ℓ) ((pointGrade ℓ Ω i).obj Q) := by
    by_cases h : i = 0
    · subst i
      let _ := A.embedding.toAlgebra
      have : FiniteDimensional (PadicAlgCl ℓ) ((extendedLambdaModules A).obj V) :=
        inferInstanceAs (Module.Finite (PadicAlgCl ℓ)
          (ULift.{u + 1} (PadicAlgCl ℓ ⊗[K] lambdaSpace K V)))
      exact Module.Finite.equiv e.toLinearEquiv
    · have := ModuleCat.isZero_iff_subsingleton.mp (hzero i h)
      have : Finite ((pointGrade ℓ Ω i).obj Q) := Finite.of_subsingleton
      infer_instance
  change categoricalTrace (D.map a) = _
  rw [pointGradeTrace ℓ Ω Q (D.map a) 1 hfinite (fun i hi => hzero i (by omega))]
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul]
  congr 2
  rw [← trace_extendedLambdaModules A v]
  exact LinearMap.trace_eq_of_linearEquiv_comp_eq e.toLinearEquiv
    (congrArg ModuleCat.Hom.hom hcomp)

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
