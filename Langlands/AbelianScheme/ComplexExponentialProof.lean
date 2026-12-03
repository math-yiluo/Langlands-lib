import Langlands.AbelianScheme.ComplexExponentialObjects
import Langlands.AlgebraicGeometry.SectionTangentNaturality

/-! # Proof of the complex exponential description of complex abelian schemes -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Manifold ContDiff

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.PointTopology Langlands.AlgebraicGeometry.PointManifold
open Langlands.Geometry.Manifold Langlands.Scheme.SectionPoint

attribute [local instance] complexPointTopology rationalSchemeTopology

variable {A B : AbelianScheme ComplexBase}

theorem complexLocalValue_complexPointMap (f : A ⟶ B) (p : ComplexPoints A)
    (V : B.X.left.Opens) (b : Γ(B.X.left, V)) :
    complexLocalValue B (complexPointMap f p) V b =
      complexLocalValue A p ((groupHom f).hom.hom.left ⁻¹ᵁ V)
        ((groupHom f).hom.hom.left.app V b) := by
  rw [complexLocalValue_eq, complexLocalValue_eq]
  exact localValue_comp (groupHom f).hom.hom V b p.toMul

/-- The algebraic Lie map is precomposition of stalk derivations with the stalk map. -/
theorem complexTangentValue_lieMap (f : A ⟶ B) (t : ComplexLie A) (V : B.X.left.Opens)
    (hV : (1 : GroupScheme.rationalPoints B.toGrp).left (IsLocalRing.closedPoint ℂ) ∈ V)
    (b : Γ(B.X.left, V))
    (hV' : (1 : GroupScheme.rationalPoints A.toGrp).left (IsLocalRing.closedPoint ℂ) ∈
      (groupHom f).hom.hom.left ⁻¹ᵁ V) :
    complexTangentValue B ((complexLieFunctor.map f).hom t) V hV b =
      complexTangentValue A t ((groupHom f).hom.hom.left ⁻¹ᵁ V) hV'
        ((groupHom f).hom.hom.left.app V b) := by
  have h := Langlands.AlgebraicGeometry.Picard.tangentSpaceAtPointDerivationEquiv_dualMap
    (groupHom f).hom.hom η[A.X] η[B.X] (IsMonHom.one_hom (groupHom f).hom.hom) t V hV b hV'
  exact h

/-- Two algebraic tangent vectors agree when their stalk derivations agree on all germs. -/
theorem complexTangentValue_ext {A : AbelianScheme ComplexBase} {t t' : ComplexLie A}
    (h : ∀ (U : A.X.left.Opens)
      (hu : (1 : GroupScheme.rationalPoints A.toGrp).left (IsLocalRing.closedPoint ℂ) ∈ U)
      (a : Γ(A.X.left, U)), complexTangentValue A t U hu a = complexTangentValue A t' U hu a) :
    t = t' := by
  letI := Langlands.AlgebraicGeometry.Picard.stalkAlgebraOver A.X.hom
    ((1 : GroupScheme.rationalPoints A.toGrp).left (IsLocalRing.closedPoint ℂ))
  letI := (Langlands.AlgebraicGeometry.Picard.rationalStalkAugmentation A.X.hom
    (1 : GroupScheme.rationalPoints A.toGrp).left
    (Over.w (1 : GroupScheme.rationalPoints A.toGrp))).toRingHom.toAlgebra
  apply (Langlands.AlgebraicGeometry.Picard.tangentSpaceAtPointDerivationEquiv A.X
    (1 : GroupScheme.rationalPoints A.toGrp)).injective
  apply Derivation.ext
  intro s
  obtain ⟨U, hu, a, rfl⟩ := A.X.left.presheaf.exists_germ_eq s
  exact h U hu a

/-- Naturality of complex exponentials which are analytic, with identity chart derivative on the
target. -/
theorem complexExponential_naturality_of_analytic (f : A ⟶ B) (EA : ComplexExponential A)
    (EB : ComplexExponential B) (hA : SmoothOfRelativeDimension EA.dimension A.X.hom)
    (hB : SmoothOfRelativeDimension EB.dimension B.X.hom)
    (hFA : letI := smoothSchemePointCharts hA;
      ContMDiff 𝓘(ℂ, Fin EA.dimension → ℂ) 𝓘(ℂ, Fin EA.dimension → ℂ) ω
        (fun x => (EA.exp x).toMul))
    (hFB : letI := smoothSchemePointCharts hB;
      ContMDiff 𝓘(ℂ, Fin EB.dimension → ℂ) 𝓘(ℂ, Fin EB.dimension → ℂ) ω
        (fun x => (EB.exp x).toMul))
    (hFBd : letI := smoothSchemePointCharts hB;
      HasFDerivAt (chartAt (Fin EB.dimension → ℂ) (1 : GroupScheme.rationalPoints B.toGrp) ∘
        fun x => (EB.exp x).toMul) (ContinuousLinearMap.id ℂ _) 0)
    (x : Fin EA.dimension → ℂ) :
    EB.exp (EB.coordinates.symm ((complexLieFunctor.map f).hom (EA.coordinates x))) =
      complexPointMap f (EA.exp x) := by
  letI := smoothSchemePointCharts hA
  letI := smoothSchemePointCharts hB
  haveI : IsCommMonObj B.toGrp.X := inferInstanceAs (IsCommMonObj B.X)
  haveI : LieGroup 𝓘(ℂ, Fin EA.dimension → ℂ) ω (GroupScheme.rationalPoints A.toGrp) :=
    GroupScheme.smoothPointLieGroup A.toGrp hA
  haveI : LieGroup 𝓘(ℂ, Fin EB.dimension → ℂ) ω (GroupScheme.rationalPoints B.toGrp) :=
    GroupScheme.smoothPointLieGroup B.toGrp hB
  let φ := GroupScheme.rationalPoints.map (groupHom f)
  have hφ := GroupScheme.contMDiff_rationalPointsMap hA hB (groupHom f)
  let FA := AddMonoidHom.toMultiplicativeLeft EA.exp
  let FB := AddMonoidHom.toMultiplicativeLeft EB.exp
  have hFA : ContMDiff 𝓘(ℂ, Fin EA.dimension → ℂ) 𝓘(ℂ, Fin EA.dimension → ℂ) ω
      (FA ∘ Multiplicative.ofAdd) := hFA
  have hFB : ContMDiff 𝓘(ℂ, Fin EB.dimension → ℂ) 𝓘(ℂ, Fin EB.dimension → ℂ) ω
      (FB ∘ Multiplicative.ofAdd) := hFB
  have hFB1 : FB (Multiplicative.ofAdd 0) = 1 := map_one FB
  have hFBd : HasMFDerivAt 𝓘(ℂ, Fin EB.dimension → ℂ) 𝓘(ℂ, Fin EB.dimension → ℂ)
      (FB ∘ Multiplicative.ofAdd) 0 (ContinuousLinearMap.id ℂ _) := by
    refine hasMFDerivAt_iff_chart.mpr ⟨(hFB 0).continuousAt, ?_⟩
    change HasFDerivAt (chartAt (Fin EB.dimension → ℂ) (FB (Multiplicative.ofAdd 0)) ∘
      FB ∘ Multiplicative.ofAdd) _ 0
    rw [hFB1]
    exact hFBd
  -- The differential of the point map, read through the exponentials.
  have hcomp : ContMDiff 𝓘(ℂ, Fin EA.dimension → ℂ) 𝓘(ℂ, Fin EB.dimension → ℂ) ω
      (φ ∘ FA ∘ Multiplicative.ofAdd) := hφ.comp hFA
  let ψ : (Fin EA.dimension → ℂ) →L[ℂ] (Fin EB.dimension → ℂ) :=
    mfderiv 𝓘(ℂ, Fin EA.dimension → ℂ) 𝓘(ℂ, Fin EB.dimension → ℂ)
      (φ ∘ FA ∘ Multiplicative.ofAdd) 0
  have hψ : HasMFDerivAt 𝓘(ℂ, Fin EA.dimension → ℂ) 𝓘(ℂ, Fin EB.dimension → ℂ)
      (φ ∘ FA ∘ Multiplicative.ofAdd) 0 ψ :=
    ((hcomp 0).mdifferentiableAt (by simp)).hasMFDerivAt
  let ψm : Multiplicative (Fin EA.dimension → ℂ) →* Multiplicative (Fin EB.dimension → ℂ) :=
    AddMonoidHom.toMultiplicative ψ.toLinearMap.toAddMonoidHom
  have hψm : HasMFDerivAt 𝓘(ℂ, Fin EA.dimension → ℂ) 𝓘(ℂ, Fin EB.dimension → ℂ)
      ((FB.comp ψm) ∘ Multiplicative.ofAdd) 0 ψ := by
    have hlin : HasMFDerivAt 𝓘(ℂ, Fin EA.dimension → ℂ) 𝓘(ℂ, Fin EB.dimension → ℂ)
        (ψ : (Fin EA.dimension → ℂ) → Fin EB.dimension → ℂ) 0 ψ :=
      hasMFDerivAt_iff_hasFDerivAt.mpr ψ.hasFDerivAt
    have hFBd' : HasMFDerivAt 𝓘(ℂ, Fin EB.dimension → ℂ) 𝓘(ℂ, Fin EB.dimension → ℂ)
        (FB ∘ Multiplicative.ofAdd) (ψ 0) (ContinuousLinearMap.id ℂ _) := by
      rw [map_zero]
      exact hFBd
    have h := hFBd'.comp 0 hlin
    rw [ContinuousLinearMap.id_comp] at h
    exact h
  have hmain : φ.comp FA = FB.comp ψm := complexLieGroupHom_ext hψ hψm
  -- Coordinates.
  have hcoord : EB.coordinates.symm ((complexLieFunctor.map f).hom (EA.coordinates x)) = ψ x := by
    apply EB.coordinates.injective
    rw [LinearEquiv.apply_symm_apply]
    refine complexTangentValue_ext fun V hV b => ?_
    have hV' : (1 : GroupScheme.rationalPoints A.toGrp).left (IsLocalRing.closedPoint ℂ) ∈
        (groupHom f).hom.hom.left ⁻¹ᵁ V := by
      have w : (1 : GroupScheme.rationalPoints A.toGrp) ≫ (groupHom f).hom.hom = 1 :=
        MonObj.one_comp _
      change ((1 : GroupScheme.rationalPoints A.toGrp) ≫ (groupHom f).hom.hom).left
        (IsLocalRing.closedPoint ℂ) ∈ V
      rw [w]
      exact hV
    rw [complexTangentValue_lieMap f _ V hV b hV']
    have hdA := EA.derivative x ((groupHom f).hom.hom.left ⁻¹ᵁ V)
      ((groupHom f).hom.hom.left.app V b) hV'
    have hdB := EB.derivative (ψ x) V b hV
    refine hdA.unique (hdB.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_))
    change complexLocalValue A (EA.exp (z • x)) ((groupHom f).hom.hom.left ⁻¹ᵁ V)
        ((groupHom f).hom.hom.left.app V b) = complexLocalValue B (EB.exp (z • ψ x)) V b
    rw [show z • ψ x = ψ (z • x) from (map_smul ψ z x).symm, ← complexLocalValue_complexPointMap]
    congr 1
    have h := congrArg (fun F : Multiplicative (Fin EA.dimension → ℂ) →*
      GroupScheme.rationalPoints B.toGrp => Additive.ofMul (F (Multiplicative.ofAdd (z • x)))) hmain
    exact h
  rw [hcoord]
  have h := congrArg (fun F : Multiplicative (Fin EA.dimension → ℂ) →*
    GroupScheme.rationalPoints B.toGrp => Additive.ofMul (F (Multiplicative.ofAdd x))) hmain
  exact h.symm

/-- Naturality of the chosen analytic exponentials. -/
theorem analyticExponential_naturality (f : A ⟶ B)
    (x : Fin (analyticExponential A).dimension → ℂ) :
    (analyticExponential B).exp ((analyticExponential B).coordinates.symm
      ((complexLieFunctor.map f).hom ((analyticExponential A).coordinates x))) =
      complexPointMap f ((analyticExponential A).exp x) :=
  complexExponential_naturality_of_analytic f _ _ (analyticExponential_dimension A)
    (analyticExponential_dimension B) (analyticExponential_contMDiff A)
    (analyticExponential_contMDiff B) (analyticExponential_hasFDerivAt B) x

/-- **The complex exponential of abelian schemes.** -/
theorem complexExponentialStatement : ComplexExponentialStatement :=
  ⟨{ obj := analyticExponential
     naturality := fun f x => analyticExponential_naturality f x }⟩

end Langlands.AbelianScheme
