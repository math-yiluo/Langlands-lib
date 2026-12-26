import Langlands.Stabilization.Local.Weighted.ModifiedIntegral
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicTest

/-! # The parabolic terms in the comparison of modified and Arthur integrals -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology Classical
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer TraceFormula.Local
open Endoscopy.Weighted.LogGerm (Torus)
open QuotientIntegration HarmonicAnalysis GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u w
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {θ : G ≅ G} {τ : M ≅ M}
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E} {T : Type} [Fintype T]
  (X : ArthurData θ τ R a T) {p : rationalPoints M} (J : X.A.Jordan p)
  (C : PointCentralizer τ p) {dg : Measure (rationalPoints G)}
  (m : OrbitMeasure dg (X.stabilizer C)) (ω : rationalPoints G →* ℂˣ)

/-- The actual Levi of a face of the chamber arrangement. -/
abbrev faceLevi (S : faces R a) : LargerLevi X.A (faceSpace R a S.val) :=
  X.larger ⟨_, Finset.mem_image_of_mem _ S.property⟩

/-- The parabolic with this Levi and this positive root set. -/
abbrev faceParabolic (S : faces R a) (h : S.val ∈ parabolics R (faceSpace R a S.val)) :=
  (faceLevi X S).heights.parabolic ⟨S.val, h⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- The lower trace formula chart, its measures and the weights read through
the Iwasawa coordinate of this face. -/
structure PerturbationFace (S : faces R a) where
  chamber : S.val ∈ parabolics R (faceSpace R a S.val)
  [affine : IsAffineHom (faceLevi X S).group.X.hom]
  D : ArthurData (faceLevi X S).twist τ (leviRoots R S.val) a T
  cen : D.cen = X.cen
  chars : D.χ = X.χ
  point : ∀ x, X.A.point x = (faceParabolic X S chamber).chart.j (D.A.point x)
  jordan : D.A.Jordan p
  semisimple : jordan.s = J.s
  correction : ArthurCorrection jordan (leviRoots R S.val) a
  dl : Measure (rationalPoints (faceLevi X S).group)
  [haar : dl.IsHaarMeasure]
  orbit : OrbitMeasure dl (D.stabilizer C)
  iwasawa : (faceParabolic X S chamber).chart.Iwasawa dg dl
  central : D.stabilizer C ≃ₜ* X.stabilizer C
  incl : ∀ z, (central z).val = (faceParabolic X S chamber).chart.i z.val
  preserve : MeasurePreserving central orbit.dh m.dh
  radical : (faceParabolic X S chamber).chart.U ≤ ω.ker
  weight : leviSpaces (leviRoots R S.val) a → LeftQuotient (X.stabilizer C) → ℂ
  readWeight : ∀ K x (u : (faceParabolic X S chamber).chart.U)
      (k : (faceParabolic X S chamber).chart.K),
    weight K (Quotient.mk _ ((faceParabolic X S chamber).chart.i x * (u.val * k.val))) =
      (D.quotientWeight C K (Quotient.mk _ x) : ℂ)

attribute [instance] PerturbationFace.haar

variable {X J C m ω} {S : faces R a}
  (B : PerturbationFace X J C m ω S)

namespace PerturbationFace

abbrev P := faceParabolic X S B.chamber

def character := ω.comp B.P.chart.i.toMonoidHom

def test (hω : Continuous (fun g => (ω g : ℂ))) :=
  B.P.chart.constantTest ω hω

/-- The Jacobian of the commutator and the ratio of square root discriminants. -/
def Compatible [IsAffineHom G.X.hom] (t : Torus F T) : Prop :=
  letI := B.affine
  let y := B.D.A.point (B.D.cen t * p)
  ∃ b : ℝ≥0, B.P.chart.Jacobian y b ∧
    sqrtDiscriminant θ (X.A.point (X.cen t * J.s)) =
      sqrtDiscriminant (faceLevi X S).twist (B.D.A.point (B.D.cen t * B.jordan.s)) *
        (B.P.chart.root y : ℂ) * (b : ℂ)

/-- Integrand on the ambient quotient, before the change of variables. -/
def density (f : SchwartzBruhat (rationalPoints G)) (t : Torus F T)
    (K : leviSpaces (leviRoots R S.val) a) (q : LeftQuotient (X.stabilizer C)) : ℂ :=
  weightedOrbit (rationalTwist θ) (X.A.point (X.cen t * p)) (X.perturbation_le C t) ω f q *
    B.weight K q

/-- The face weight after multiplication by Arthur's correction. -/
def correctedWeight (t : Torus F T) (q : LeftQuotient (X.stabilizer C)) : ℂ :=
  ∑ K : leviSpaces (leviRoots R S.val) a,
    leviCorrection (leviRoots R S.val) a K.val (B.D.arthurFamily B.correction t) * B.weight K q

variable (hω : Continuous (fun g => (ω g : ℂ))) (f : SchwartzBruhat (rationalPoints G))

def sum (t : Torus F T) : ℂ :=
  letI := B.affine
  B.D.arthurSum B.jordan B.correction C B.orbit B.character (B.test hω f) t

def integral : ℂ :=
  letI := B.affine
  B.D.arthurWeightedJ B.jordan B.correction C B.orbit B.character (B.test hω f)

end PerturbationFace

variable (Q : ArthurCorrection J R a)

/-- The pointwise weight form of the product formula used before II.1.5(2). -/
def FaceExpansion (ρ : E → E) (B : ∀ S, PerturbationFace X J C m ω S) (t : Torus F T) : Prop :=
  let c := correctionFamily a (exponentDifference X J Q ρ) (perturbationBase a F X.χ t)
  ∀ q : LeftQuotient (X.stabilizer C),
    ∑ L : leviSpaces R a, leviCorrection R a L.val (modifiedFamily X J Q ρ t) *
        (X.quotientWeight C L q : ℂ) =
      ∑ S : faces R a, comparisonPrime R a c S.val * (B S).correctedWeight t q

end Langlands.Stabilization.Local.Weighted
