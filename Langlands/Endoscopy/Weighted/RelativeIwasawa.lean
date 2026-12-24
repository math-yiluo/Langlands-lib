import Langlands.Endoscopy.Weighted.RelativeParabolic
import Langlands.Endoscopy.Weighted.IwasawaChange
import Langlands.Endoscopy.Weighted.CentralProjection.IwasawaVertices

/-! # Relative heights from rational Iwasawa data -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Plancherel
open Langlands.Endoscopy.SimultaneousTransfer
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight CentralProjection

attribute [local instance] twistedHeightTopology
universe t e d v y w z

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {G M MD L : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine MD.X.left]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {D : Type d} [Group D] [TopologicalSpace D]
  {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R' R : Finset E} {b a : Submodule ℝ E}

/-- Positive sign convention for the ordinary logarithmic height. The vertices
`IwasawaFamily.raw` already include Arthur's minus sign. -/
def ordinaryHeight (A : IwasawaFamily D MD ↥(parabolics R a))
    (π : (rationalCharacters MD →+ ℝ) →ₗ[ℝ] a) (x : D) (S : Finset E) : a := by
  classical
  exact if h : S ∈ parabolics R a then -A.raw π x ⟨S, h⟩ else 0

/-- On a face the inner Levi maps into the ambient Levi. In each refining
chamber its Iwasawa decomposition has a radical factor killed by the fine
projection and by the absolute values of the ambient Levi characters. -/
structure RelativeIwasawaFace [MeasurableSpace D] [IsAffine L.X.left]
    {Y : Type y} [TopologicalSpace Y] {BD : TwistedSpace D Y}
    {N : Type w} [Group N] [TopologicalSpace N] [MeasurableSpace N]
    {Y₀ : Type z} [TopologicalSpace Y₀] {B₀ : TwistedSpace N Y₀}
    (C : TwistedHeightData B U M R' b) (A : IwasawaFamily D MD ↥(parabolics R a))
    (j : D →* rationalPoints G) (Q V : Finset E) (J : ParabolicChart BD B₀)
    (T : TwistedHeightData B U L R' (faceSpace R' b Q)) (ψ : N →ₜ* rationalPoints L)
    (K : Subgroup N) : Prop where
  coarse : CoarseIwasawa C Q T
  level : J.K ≤ A.K.toSubgroup
  levi : ∀ l, j (J.i l) = T.embedM (ψ l)
  radical : ∀ n ∈ J.U, j n ∈ T.N Q
  inside : ∀ (S : ↥(parabolics R a)), V ⊆ S.val → ∀ l (n : J.U),
    ∃ p : A.par S, p.val = J.i l * n.val * (J.i l)⁻¹ ∧ A.proj S p = 1
  compact : IsCompact (K : Set N)
  small : ∀ k ∈ K, J.i k ∈ A.K
  factor : ∀ (S : ↥(parabolics R a)), V ⊆ S.val → ∀ l : N,
    ∃ (p : A.par S) (r : N) (m : rationalPoints MD), ∃ k ∈ K,
      J.i l = p.val * A.incl m * J.i k ∧ A.proj S p = 1 ∧
      p.val = J.i r ∧ ψ r ∈ rationalCommonNormKernel L

/-- The actual ambient and ordinary heights form a relative pair and satisfy
all face identities simultaneously on charts with the indicated factorizations. -/
def RelativeIwasawaStatement : Prop :=
  ∀ {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M MD : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [IsAffine MD.X.left] {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
    {D : Type d} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [MeasurableSpace D]
    {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R' R : Finset E} {b a : Submodule ℝ E}
    (C : TwistedHeightData B U M R' b) (A : IwasawaFamily D MD ↥(parabolics R a))
    (π : (rationalCharacters MD →+ ℝ) →ₗ[ℝ] a) (j : D →* rationalPoints G) (rM : MD ⟶ M),
    (∀ m, j (A.incl m) = C.embedM (rationalPoints.map rM m)) →
    (∀ h : rationalCharacters MD →+ ℝ,
      (C.project (h.comp (characterRestrict rM)) : E) = b.starProjection (π h : E)) →
    (∀ x, IsPositiveOrthogonalSet R a (-ordinaryHeight A π x)) →
    ∃ H : RelativeHeights U j R' R b a, H.K = C.height ∧ H.H = ordinaryHeight A π ∧
      H.M = A.incl.range ∧ H.κ = A.K ∧
      ∀ {Y : Type y} [TopologicalSpace Y] {BD : TwistedSpace D Y}
        {N : Type w} [Group N] [TopologicalSpace N] [MeasurableSpace N]
        {Y₀ : Type z} [TopologicalSpace Y₀] {B₀ : TwistedSpace N Y₀}
        {L : GroupScheme (Spec (CommRingCat.of F))} [IsAffine L.X.left]
        {Q V : Finset E} {J : ParabolicChart BD B₀}
        {T : TwistedHeightData B U L R' (faceSpace R' b Q)} {ψ : N →ₜ* rationalPoints L}
        {K : Subgroup N}, RelativeIwasawaFace C A j Q V J T ψ K → H.OnFace Q V J

end Langlands.Endoscopy.Weighted.Unramified
