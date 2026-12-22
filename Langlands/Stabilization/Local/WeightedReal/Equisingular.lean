import Langlands.Endoscopy.Transfer.Archimedean
import Langlands.Endoscopy.MW.Parabolic
import Langlands.Endoscopy.SimultaneousTransfer.LeviCoordinates
import Langlands.Endoscopy.SimultaneousTransfer.SchemeCentralizer
import Langlands.Endoscopy.Weighted.LieClassChangeProof
import Langlands.GroupScheme.FiniteOrderStableTorusReduction
import Langlands.LinearAlgebra.JordanChevalleyFunctoriality
import Langlands.LinearAlgebra.GMFamilyOrthogonalSetLimitStatement

/-! # Real twisted weighted orbital integrals on the equisingular locus -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Analysis Langlands.GMFamily
open Langlands.QuotientIntegration Langlands.LinearAlgebra
open SimultaneousTransfer Langlands.Endoscopy.Weighted
open scoped CategoryTheory.MonObj Manifold ContDiff SimultaneousTransfer.PointInstances
  Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}

/-- A chart for the Levi space in the chart of the ambient twisted space. -/
structure LeviChart (θ : G ≅ G) (τ : M ≅ M) where
  reductive : IsConnectedReductive G
  outer : FiniteGeometricOuterOrder θ
  leviOuter : FiniteGeometricOuterOrder τ
  j : M ⟶ G
  z : rationalPoints G
  twist : τ.hom ≫ j = j ≫ (adjointAt θ z).hom

/-- Use the rational origin of an MW Levi space, keeping its chosen Levi model. -/
def LeviChart.ofLeviSpace (L : MW.LeviSpace θ) (h : FiniteGeometricOuterOrder θ)
    (hM : FiniteGeometricOuterOrder L.origin.actM) : LeviChart θ L.origin.actM where
  reductive := L.reductive
  outer := h
  leviOuter := hM
  j := L.m
  z := L.origin.z
  twist := by
    rw [MW.ParabolicPair.m, ← Category.assoc, L.origin.restrictM, Category.assoc,
      L.origin.restrictP, Category.assoc]

/-- A parabolic with the given Levi embedding and radical stable under the origin. -/
structure RealParabolic (D : LeviChart θ τ) where
  P : GroupScheme (Spec (CommRingCat.of ℝ))
  U : GroupScheme (Spec (CommRingCat.of ℝ))
  incl : P ⟶ G
  levi : M ⟶ P
  radical : U ⟶ P
  parabolic : IsParabolicSubgroup incl
  rational : IsRationalLeviSubgroup levi
  sameLevi : levi ≫ incl = D.j
  unipotent : LeviSubgroup.IsGeometricUnipotentRadical radical
  decomposition : IsIso (subgroupMultiplication levi radical)
  action : U ≅ U
  stable : action.hom ≫ radical ≫ incl = (radical ≫ incl) ≫ (adjointAt θ D.z).hom

/-- Represent the full twisted centralizer, without a semisimplicity condition. -/
structure RealCentralizer (τ : M ≅ M) (p : rationalPoints M) where
  Z : GroupScheme (Spec (CommRingCat.of ℝ))
  [smooth : Smooth Z.X.hom]
  [affine : IsAffineHom Z.X.hom]
  i : Z ⟶ M
  represents : (endomorphismFixedSubgroup (adjointAt τ p).hom).IsRepresentedBy i

attribute [instance] RealCentralizer.smooth RealCentralizer.affine

variable (D : LeviChart θ τ) {p : rationalPoints M} (C : RealCentralizer τ p)

/-- The ambient point representing the element of the Levi space. -/
def LeviChart.point (p : rationalPoints M) : rationalPoints G := rationalPoints.map D.j p * D.z

/-- Equality of connected algebraic centralizers via the Levi embedding. -/
def Equisingular : Prop :=
  ∃ (B : RealCentralizer θ (D.point p)) (e : identityComponent C.Z ≅ identityComponent B.Z),
    e.hom ≫ identityComponentι B.Z ≫ B.i = identityComponentι C.Z ≫ C.i ≫ D.j

/-- Real points of the algebraic identity component of the Levi centralizer,
viewed in the ambient group. -/
def LeviChart.stabilizer : Subgroup (rationalPoints G) :=
  (neutralPoints C.i).map (rationalPoints.map D.j)

lemma LeviChart.point_conj (x p : rationalPoints M) :
    D.point ((rationalTwist τ).conj x p) =
      (rationalTwist θ).conj (rationalPoints.map D.j x) (D.point p) := by
  have he : rationalPoints.map D.j (rationalPoints.map τ.hom x) =
      rationalPoints.map (adjointAt θ D.z).hom (rationalPoints.map D.j x) := by
    simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, D.twist]
  have he' : rationalPoints.map (adjointAt θ D.z).hom (rationalPoints.map D.j x) =
      D.z * rationalPoints.map θ.hom (rationalPoints.map D.j x) * D.z⁻¹ := by
    rw [rationalPoints.map_apply, adjointAt, Iso.trans_hom, Grp.comp_hom_hom,
      ← Category.assoc, comp_innerIso_hom, FiniteOrderStableTorusReduction.constantPoint_base]
    rfl
  change rationalPoints.map D.j (x⁻¹ * p * rationalPoints.map τ.hom x) * D.z =
    (rationalPoints.map D.j x)⁻¹ * (rationalPoints.map D.j p * D.z) *
      rationalPoints.map θ.hom (rationalPoints.map D.j x)
  rw [map_mul, map_mul, map_inv, he, he']
  simp only [mul_assoc, inv_mul_cancel, mul_one]

lemma LeviChart.stabilizer_le : D.stabilizer C ≤ (rationalTwist θ).centralizer (D.point p) := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' : (rationalTwist τ).conj x p = p :=
    (schemeCentralizer M τ p C.Z C.i C.represents).2.1 hx
  change (rationalTwist θ).conj (rationalPoints.map D.j x) (D.point p) = D.point p
  rw [← D.point_conj, hx']

/-- Absolute real logarithms on rational characters. -/
def logHeight (m : rationalPoints M) : rationalCharacters M →+ ℝ where
  toFun χ := Real.log |(rationalCharacterEval χ m : ℝ)|
  map_zero' := by simp [rationalCharacterEval_zero]
  map_add' χ ψ := by
    rw [rationalCharacterEval_add, Units.val_mul, abs_mul, Real.log_mul]
    · exact abs_ne_zero.mpr (Units.ne_zero _)
    · exact abs_ne_zero.mpr (Units.ne_zero _)

lemma logHeight_mul (m n : rationalPoints M) : logHeight (m*n) = logHeight m + logHeight n := by
  ext χ
  change Real.log |(rationalCharacterEval χ (m*n) : ℝ)| = _
  rw [map_mul, Units.val_mul, abs_mul, Real.log_mul]
  · rfl
  · exact abs_ne_zero.mpr (Units.ne_zero _)
  · exact abs_ne_zero.mpr (Units.ne_zero _)

/-- The positive square root of the real absolute moving determinant, taken
on the semisimple part of the adjoint operator. -/
def realDiscriminantRoot [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (θ : G ≅ G) (p : rationalPoints G) : ℝ :=
  Real.sqrt |movingDet (jordanSemisimplePart (adjointDifferential θ p))|

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Projected Iwasawa heights in common Euclidean coordinates. The parabolics
run over all the stable parabolics with the given Levi. -/
structure RealParabolicHeights (D : LeviChart θ τ) (R : Finset E) (a : Submodule ℝ E) where
  roots : IsRootSet R
  flat : IsLeviSpace R a
  par : ↥(parabolics R a) → RealParabolic D
  covers : ∀ P : RealParabolic D, ∃ S, ∃ e : (par S).P ≅ P.P, e.hom ≫ P.incl = (par S).incl
  K : Subgroup (rationalPoints G)
  compact : IsCompact (K : Set (rationalPoints G))
  maximal : ∀ L : Subgroup (rationalPoints G), IsCompact (L : Set (rationalPoints G)) → K ≤ L → L ≤ K
  project : (rationalCharacters M →+ ℝ) →ₗ[ℝ] relativeSpace R a
  onto : Function.Surjective project
  invariant : ∀ u v, (∀ χ, characterRestrict τ.hom χ = χ → u χ = v χ) → project u = project v
  height : ↥(parabolics R a) → rationalPoints G → relativeSpace R a
  factor : ∀ S g, ∃ (m : rationalPoints M) (n : rationalPoints (par S).U) (k : K),
    g = rationalPoints.map D.j m * rationalPoints.map ((par S).radical ≫ (par S).incl) n * k.val
  height_eq : ∀ S (m : rationalPoints M) (n : rationalPoints (par S).U) (k : K),
    height S (rationalPoints.map D.j m * rationalPoints.map ((par S).radical ≫ (par S).incl) n *
      k.val) = project (logHeight m)
  positive : ∀ g S T (v : a), IsAdjacentAlong R a S.val T.val v →
    ∃ r : ℝ, 0 ≤ r ∧ Submodule.inclusion inf_le_left (height T g - height S g) = r • v

variable {D} {R : Finset E} {a : Submodule ℝ E} (A : RealParabolicHeights D R a)
  [MeasurableSpace E] [BorelSpace E] (dV : Measure (relativeSpace R a)) [dV.IsAddHaarMeasure]

omit [LocallyOfFiniteType G.X.hom] in
/-- Arthur's hull volume is left invariant by all Levi elements. -/
lemma RealParabolicHeights.volume_mul (m : rationalPoints M) (g : rationalPoints G) :
    arthurWeight dV (fun S => -A.height S (rationalPoints.map D.j m * g)) =
      arthurWeight dV (fun S => -A.height S g) := by
  have ht : (fun S => -A.height S (rationalPoints.map D.j m * g)) =
      fun S => -A.project (logHeight m) + -A.height S g := by
    funext S
    obtain ⟨x, n, k, rfl⟩ := A.factor S g
    rw [← mul_assoc, ← mul_assoc, ← map_mul, A.height_eq, A.height_eq, logHeight_mul,
      map_add, neg_add]
  rw [ht, arthurWeight_add_const]

/-- Volume of the convex hull of the negative heights on the left quotient. -/
def RealParabolicHeights.orbitWeight (C : RealCentralizer τ p) :
    LeftQuotient (D.stabilizer C) → ℝ :=
  descend _ (fun g => arthurWeight dV (fun S => -A.height S g)) (by
    intro h g
    obtain ⟨m, _, hm⟩ := h.property
    rw [← hm, A.volume_mul])

/-- The density before the discriminant factor. -/
def equisingularDensity (C : RealCentralizer τ p) (w : rationalPoints G →* ℂˣ)
    (f : rationalPoints G → ℂ) (q : LeftQuotient (D.stabilizer C)) : ℂ :=
  weightedOrbit (rationalTwist θ) (D.point p) (D.stabilizer_le C) w f q *
    (A.orbitWeight dV C q : ℂ)

variable [IsAffineHom G.X.hom] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [ChartedSpace V (rationalPoints G)]

/-- MW II.1.2 on the equisingular locus. The measure of the denominator
is `m.dh` on the image of the neutral algebraic centralizer. -/
def equisingularJ (C : RealCentralizer τ p) (_h : Equisingular D C)
    {dg : Measure (rationalPoints G)} (m : OrbitMeasure dg (D.stabilizer C))
    (w : rationalPoints G →* ℂˣ) (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) : ℂ :=
  (realDiscriminantRoot θ (D.point p) : ℂ) * ∫ q, equisingularDensity A dV C w f.val q ∂m.ν

end Langlands.Stabilization.Local.WeightedReal
