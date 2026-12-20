import Langlands.Endoscopy.Weighted.FaceDescent

/-! # Outer Iwasawa variable in centralizer descent -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.ChamberWeight
open GroupScheme GMFamily Langlands.AlgebraicGeometry.PointTopology

universe u r v w

attribute [local instance] twistedHeightTopology

variable {F : Type r} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M L : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  [IsAffine L.X.left] {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R' : Finset E} {b : Submodule ℝ E}

/-- The finer Levi maps into the larger one with projected heights. Its
radical in each refining chamber splits off a Levi factor of height zero. -/
structure CoarseIwasawa (A : TwistedHeightData B U M R' b) (Q : Finset E)
    (T : TwistedHeightData B U L R' (faceSpace R' b Q)) : Prop where
  chamber : Q ∈ parabolics R' (faceSpace R' b Q)
  levi : ∀ m, ∃ l, A.embedM m = T.embedM l ∧
    (T.leviHeight l : E) = (faceSpace R' b Q).starProjection (A.leviHeight m : E)
  radical : ∀ P ∈ parabolics R' b, Q ⊆ P → ∀ n ∈ A.N P,
    ∃ z ∈ T.N Q, ∃ l, n = z * T.embedM l ∧ T.leviHeight l = 0

/-- At a point `j x * y`, separate the projected height change and then
compute both factors of a summand in centralizer parabolic coordinates. -/
def IwasawaChangeStatement : Prop :=
  ∀ (F : Type r) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M D MD : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [IsAffine D.X.left] [IsAffine MD.X.left] {X : Type v} {Y : Type w}
    {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
    {BD : TwistedSpace (rationalPoints D) Y} {UD : TwistedUnit BD}
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R' R : Finset E} {b a : Submodule ℝ E}
    (C : CentralizerHeightData B U M R' b BD UD MD R a),
    IsRootSet R' → IsLeviSpace R' b → IsRootSet R → IsLeviSpace R a → b ≤ a →
    ∀ (A : FaceSections R' R b a) (f : Finset E → E → ℂ), SeparateHeights R' b f →
    ∀ (Ω : Type) [Fintype Ω] (β α : Ω → E) (c : Ω → ℝ), ProjectsRoots R' R b β α c →
    ∀ (t : Ω → ℝ) (x : rationalPoints D) (y : rationalPoints G),
    IsPositiveOrthogonalSet R' b (-C.twisted.height (C.j x * y)) →
    IsPositiveOrthogonalSet R' b (-C.twisted.height (C.j x)) →
    IsPositiveOrthogonalSet R a (-C.centralizer.height x) →
    let change := C.twisted.height (C.j x * y) - C.twisted.height (C.j x)
    (∃ p, ProjectsOnFaces R' b change p) ∧ ∀ p, ProjectsOnFaces R' b change p →
      twistedWeight R' b (modified b (C.twisted.height (C.j x * y)) β (c * t)) =
        (∑ Q ∈ faces R' b, f Q (p Q) * ∑ J ∈ A.support Q,
          (dDescent b (centralSpace (leviRoots R' Q)) a J : ℂ) *
            retainedWeight R a (C.centralizer.height x) α t (A.selected Q J)) ∧
      ∀ Q ∈ faces R' b, ∀ J ∈ A.support Q,
        ∀ {L : GroupScheme (Spec (CommRingCat.of F))} [IsAffine L.X.left]
          (T : TwistedHeightData B U L R' (faceSpace R' b Q)), CoarseIwasawa C.twisted Q T →
        ∀ m n k : rationalPoints D, x = m * n * k → k ∈ UD.K →
        (∃ z ∈ T.N Q, ∃ l, C.j (m * n) = z * T.embedM l) →
        (∀ P ∈ parabolics R a, A.selected Q J ⊆ P → m * n * m⁻¹ ∈ C.centralizer.N P) →
          p Q = (T.height (C.j k * y) Q : E) ∧
          retainedWeight R a (C.centralizer.height x) α t (A.selected Q J) =
            retainedWeight R a (C.centralizer.height m) α t (A.selected Q J)

end Langlands.Endoscopy.Weighted.ChamberWeight
