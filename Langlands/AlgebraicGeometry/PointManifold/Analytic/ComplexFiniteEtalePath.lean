import Langlands.AlgebraicGeometry.FiniteEtale.Definitions
import Langlands.AlgebraicGeometry.PointManifold.Analytic.UnramifiedLocalDiffeomorph
import Langlands.AlgebraicGeometry.PointTopology.LocalFieldProperPointProofs
import Langlands.AlgebraicGeometry.PointTopology.SchemeHausdorffProofs
import Langlands.AlgebraicGeometry.PointTopology.RationalSchemePoints
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Homotopy.Lifting

/-! # Analytic path transport of actual finite étale fibers -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Function Set Topology
open scoped Manifold unitInterval

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AlgebraicGeometry.FiniteEtale

open PointTopology PointManifold.Analytic

local notation "CBase" => Spec (CommRingCat.of ℂ)
local notation "RP" => fun X => RingPoint ℂ X ℂ
local notation "Pts" => RationalPoint ℂ
local instance (X : Over CBase) : TopologicalSpace (RP X) := schemePointTopology ℂ X ℂ
local instance (X : Over CBase) : TopologicalSpace (Pts X) := rationalSchemeTopology ℂ X

/-- The actual scheme of a finite étale cover equipped with its complex
coefficient map. -/
abbrev overComplex (S : Over CBase) (Y : Cover S.left) : Over CBase :=
  Over.mk (Y.obj.hom ≫ S.hom)

/-- The relative finite étale map regarded as a morphism over `Spec ℂ`. -/
def overComplexProjection (S : Over CBase) (Y : Cover S.left) : overComplex S Y ⟶ S :=
  Over.homMk Y.obj.hom rfl

/-- The complex map induced by a morphism of actual finite étale covers. -/
def overComplexMap {S : Over CBase} {Y Z : Cover S.left} (f : Y ⟶ Z) :
    overComplex S Y ⟶ overComplex S Z :=
  Over.homMk f.hom.left (by
    change f.hom.left ≫ Z.obj.hom ≫ S.hom = Y.obj.hom ≫ S.hom
    rw [← Category.assoc, Over.w f.hom])

@[simp] theorem overComplexMap_projection {S : Over CBase} {Y Z : Cover S.left} (f : Y ⟶ Z) :
    overComplexMap f ≫ overComplexProjection S Z = overComplexProjection S Y := by
  apply Over.OverMorphism.ext
  exact Over.w f.hom

/-- On a smooth affine complex base of fixed relative dimension, the
finite étale map on the original scheme points is a covering map. -/
theorem isCoveringMap_complexPoints {S : Over CBase} [IsAffine S.left] {d : ℕ}
    (hS : SmoothOfRelativeDimension d S.hom) (Y : Cover S.left) :
    IsCoveringMap (fun p : Pts (overComplex S Y) => p ≫ overComplexProjection S Y) := by
  let X := overComplex S Y
  let f := overComplexProjection S Y
  let g (p : RP X) : RP S := p ≫ f
  let : IsFinite f.left := Y.property.1
  let : Etale f.left := Y.property.2
  let : IsAffine X.left := isAffine_of_isAffineHom f.left
  let : SmoothOfRelativeDimension d S.hom := hS
  have hX : SmoothOfRelativeDimension d X.hom := by
    have : SmoothOfRelativeDimension 0 f.left :=
      (Etale.iff_smoothOfRelativeDimension_zero _).mp inferInstance
    rw [← Over.w f, ← Nat.zero_add d]
    infer_instance
  let : SmoothOfRelativeDimension d X.hom := hX
  let : Smooth X.hom := SmoothOfRelativeDimension.smooth (n := d) X.hom
  let : Smooth S.hom := SmoothOfRelativeDimension.smooth (n := d) S.hom
  let : IsSeparated S.hom := IsSeparated.of_isAffineHom S.hom
  let : IsSeparated X.hom := IsSeparated.of_isAffineHom X.hom
  have hnondiscrete : ¬ DiscreteTopology ℂ := by
    intro H
    let := H
    obtain ⟨z, hz⟩ := NormedField.exists_one_lt_norm ℂ
    exact (not_lt_of_ge (NormedDivisionRing.norm_le_one_of_discrete z)) hz
  have hproper : IsProperMap g := schemePointLocalProperness_proof ℂ hnondiscrete X S f
  have hlocal : IsLocalHomeomorph g := by
    show @IsLocalHomeomorph _ _ (schemePointTopology ℂ X ℂ) (schemePointTopology ℂ S ℂ) g
    rw [schemePointTopology_eq_affine ℂ X ℂ, schemePointTopology_eq_affine ℂ S ℂ]
    let : TopologicalSpace (RP X) := instTopologicalSpaceRingPointOfIsAffineLeftScheme ℂ X ℂ
    let : TopologicalSpace (RP S) := instTopologicalSpaceRingPointOfIsAffineLeftScheme ℂ S ℂ
    let := smoothAffineChartedSpace ℂ X d hX
    let := smoothAffineChartedSpace ℂ S d hS
    exact (smoothAffine_isLocalDiffeomorph_etale hX hS f).isLocalHomeomorph
  let : T2Space (RP X) := t2Space_schemePointTopology ℂ ℂ X
  have hfinite (q : RP S) : (g ⁻¹' {q}).Finite := by
    have hdiscrete : IsDiscrete (g ⁻¹' {q}) := by
      apply IsDiscrete.of_openPartialHomeomorph g subset_rfl
      intro p _
      obtain ⟨e, he, heq⟩ := hlocal p
      exact ⟨e, he, heq.symm⟩
    exact (hproper.isCompact_preimage isCompact_singleton).finite hdiscrete
  have hcov : IsCoveringMap g := isCoveringMap_iff_isCoveringMapOn_univ.mpr
    (hproper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun q _ => hfinite q)
      (by simpa only [preimage_univ] using hlocal.isLocalHomeomorphOn))
  rw [rationalPointMap_eq_comp f]
  exact (hcov.comp_homeomorph (rationalSchemePointHomeomorph ℂ X)).homeomorph_comp
    (rationalSchemePointHomeomorph ℂ S).symm

variable {S : Over CBase} [IsAffine S.left] {d : ℕ}
  (hS : SmoothOfRelativeDimension d S.hom)
  {p q : Pts S} (γ : Path p q)

/-- The field-valued fiber of a cover is the actual point fiber of its
underlying complex projection. -/
def complexPointFiberEquiv (p : Pts S) (Y : Cover S.left) :
    Fiber p.left Y ≃ {x : Pts (overComplex S Y) // x ≫ overComplexProjection S Y = p} where
  toFun x :=
    ⟨Over.homMk x.left (by
      change x.left ≫ Y.obj.hom ≫ S.hom = 𝟙 CBase
      rw [← Category.assoc, Over.w x]
      exact Over.w p), by
      apply Over.OverMorphism.ext
      exact Over.w x⟩
  invFun x := Over.homMk x.val.left (congrArg (fun r : Pts S => r.left) x.property)
  left_inv x := by apply Over.OverMorphism.ext; rfl
  right_inv x := by apply Subtype.ext; apply Over.OverMorphism.ext; rfl

private def complexFiberPath (Y : Cover S.left) : Fiber p.left Y ≃ Fiber q.left Y :=
  (complexPointFiberEquiv p Y).trans
    ((Equiv.ofBijective ((isCoveringMap_complexPoints hS Y).monodromy (.mk γ))
      ((isCoveringMap_complexPoints hS Y).monodromy_bijective (.mk γ))).trans
        (complexPointFiberEquiv q Y).symm)

private theorem complexFiberPath_eq_of_lift (Y : Cover S.left)
    (x : Fiber p.left Y) (F : C(unitInterval, Pts (overComplex S Y)))
    (hF : (fun r : Pts (overComplex S Y) => r ≫ overComplexProjection S Y) ∘ F = γ)
    (h₀ : F 0 = (complexPointFiberEquiv p Y x).val) :
    (complexPointFiberEquiv q Y (complexFiberPath hS γ Y x)).val = F 1 := by
  change (complexPointFiberEquiv q Y ((complexPointFiberEquiv q Y).symm
    ((isCoveringMap_complexPoints hS Y).monodromy (.mk γ) (complexPointFiberEquiv p Y x)))).val = _
  rw [Equiv.apply_symm_apply]
  exact (isCoveringMap_complexPoints hS Y).monodromy_eq_apply_one hF h₀

private theorem complexFiberPath_naturality {Y Z : Cover S.left} (f : Y ⟶ Z)
    (x : Fiber p.left Y) :
    complexFiberPath hS γ Z (x ≫ f.hom) = complexFiberPath hS γ Y x ≫ f.hom := by
  let c := isCoveringMap_complexPoints hS Y
  let y := (complexPointFiberEquiv p Y x).val
  have hy : γ 0 = y ≫ overComplexProjection S Y :=
    γ.source.trans (complexPointFiberEquiv p Y x).property.symm
  let F := c.liftPath γ y hy
  have hF := c.liftPath_lifts γ y hy
  have h₀ := c.liftPath_zero γ y hy
  let m := overComplexMap f
  let G : C(unitInterval, Pts (overComplex S Z)) :=
    (⟨fun z => z ≫ m, continuous_rationalSchemePointMap ℂ m⟩ : C(_, _)).comp F
  have hG : (fun r : Pts (overComplex S Z) => r ≫ overComplexProjection S Z) ∘ G = γ := by
    funext t
    change (F t ≫ m) ≫ overComplexProjection S Z = γ t
    rw [Category.assoc, overComplexMap_projection]
    exact congrFun hF t
  have hG₀ : G 0 = (complexPointFiberEquiv p Z (x ≫ f.hom)).val := by
    change F 0 ≫ m = _
    rw [h₀]
    rfl
  have hY := complexFiberPath_eq_of_lift hS γ Y x F hF h₀
  have hZ := complexFiberPath_eq_of_lift hS γ Z (x ≫ f.hom) G hG hG₀
  apply (complexPointFiberEquiv q Z).injective
  apply Subtype.ext
  rw [hZ]
  change F 1 ≫ m = (complexPointFiberEquiv q Y (complexFiberPath hS γ Y x)).val ≫ m
  rw [hY]

/-- Lifting one analytic path to every finite étale cover gives an
isomorphism of the two actual finite fiber functors. -/
def complexFiberFunctorPath
    (hp : ∀ Y : Cover S.left, Finite (Fiber p.left Y))
    (hq : ∀ Y : Cover S.left, Finite (Fiber q.left Y)) :
    fiberFunctor p.left hp ≅ fiberFunctor q.left hq :=
  NatIso.ofComponents (fun Y => FintypeCat.equivEquivIso (complexFiberPath hS γ Y))
    (fun f => by
      ext x : 1
      exact complexFiberPath_naturality hS γ f x)

/-- The fiber functor isomorphism sends the starting point of any continuous
lift to its endpoint. This applies in particular to continuous torsion
sections on an analytic period neighborhood. -/
theorem complexFiberFunctorPath_eq_of_lift
    (hp : ∀ Y : Cover S.left, Finite (Fiber p.left Y))
    (hq : ∀ Y : Cover S.left, Finite (Fiber q.left Y))
    (Y : Cover S.left) (x : Fiber p.left Y) (F : C(unitInterval, Pts (overComplex S Y)))
    (hF : (fun r : Pts (overComplex S Y) => r ≫ overComplexProjection S Y) ∘ F = γ)
    (h₀ : F 0 = (complexPointFiberEquiv p Y x).val) :
    (complexPointFiberEquiv q Y ((complexFiberFunctorPath hS γ hp hq).hom.app Y x)).val = F 1 :=
  complexFiberPath_eq_of_lift hS γ Y x F hF h₀

end Langlands.AlgebraicGeometry.FiniteEtale
