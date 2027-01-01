import Langlands.Endoscopy.Classification.LocalPrincipalWeylOrientations

/-! # Geometric chambers for a principal paired cut -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open Langlands.GroupScheme Langlands.GeneralLinear SimultaneousTransfer ClassicalTits
open GaloisPointComparison TwistedAubert Aubert.ActualCutComplex
open scoped PointInstances
universe u v r

/-- Coordinates on the two ambient groups. On the ordinary side the
Galois action can additionally exchange the last pair in the nonsplit form. -/
structure PairedAction {F : Type u} [Field F] [TopologicalSpace F]
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine H.X.left]
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} (N : NormData α (Iso.refl H))
    {E : Type r} (R : Index E) (l : Kind) (n : ℕ) (K : Type v) [NormedField K] where
  kind : (l = .odd ∧ R = .oddSO n) ∨ (l = .symplectic ∧ R = .sp n) ∨
    (l = .even ∧ ∃ disc h, R = .evenO n disc h)
  source : rationalPoints (geometricGroup G) →* GeneralLinear (l.dual.dim n) K
  target : rationalPoints (geometricGroup H) →* GeneralLinear (l.dim n) K
  onto : Function.Surjective source
  image : ∀ x, x ∈ target.range ↔ ordinaryMatrices n K l x
  twist : ∀ x, source (rationalPoints.mapEquiv (geometricTwist α) x) =
    glTwist (1 : K ≃ₐ[K] K) (l.dual.dim n) (one_mul _) (source x)
  torus : ∀ t, let p := N.chart.sourceT t * N.chart.e
               let q := N.chart.targetT (N.chart.ξPoints t) * N.chart.e'
               ∃ (a : Coord l.dual n → Kˣ) (e : PairedDiagonal l n K),
                 (source p).val = Matrix.diagonal (fun i => (a i : K)) ∧
                 (target q).val = Matrix.diagonal (fun i => (e.d i : K)) ∧
                 ∀ i, ‖((a (left l.dual i) / a (left l.dual i).rev : Kˣ) : K)‖ =
                   ‖(e.d (left l i) : K)‖
  coeff : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → K →+* K
  norm : ∀ σ z, ‖coeff σ z‖ = ‖z‖
  exchange : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → Bool
  nonsplit : (∃ σ, exchange σ = true) ↔ ∃ disc h, R = .evenO n (some disc) h
  sourceGal : ∀ σ x, source (rationalConjugate F (AlgebraicClosure F) G σ x) =
    Matrix.GeneralLinearGroup.map (coeff σ) (source x)
  targetGal : ∀ σ x, let g := weylBasis K l n (exchange σ)
                     target (rationalConjugate F (AlgebraicClosure F) H σ x) =
                       g⁻¹ * Matrix.GeneralLinearGroup.map (coeff σ) (target x) * g

/-- Given the ambient matrix actions, Levi images and origins, construct
weight matrices whose chambers satisfy all four geometric conditions of
`PinnedChambers.ofModels` at every contracting Galois-fixed scale. -/
def PairedCutStatement : Prop :=
  ∀ {F : Type u} [Field F] [TopologicalSpace F] {K : Type v} [NormedField K] [CharZero K]
    {G H M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine M.X.left]
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {β : M ≅ M} {N : NormData α (Iso.refl H)} (L : LeviCoordinates α β)
    {E : Type r} {R : Index E} {l : Kind} {n : ℕ} (P : PairedAction N R l n K)
    (s : Cuts R.degree) (h : R.degree = l.dual.dim n), reflect s = s →
    let t : Cuts (l.dual.dim n) := h ▸ s
    let B := shape t
    let f := pairedProfile l (fun i : Fin n => cutWeight B (B.coordinateBlock (left l.dual i)))
    let D := BlockShape.ofLabels f
    let J := ↥(weyl R s)
    let g := fun j : J => weylBasis K l n j.val
    ∀ {U : J → GroupScheme (Spec (CommRingCat.of F))} [∀ j, IsAffine (U j).X.left]
      (Q : ∀ j, LeviCoordinates (Iso.refl H) (Iso.refl (U j))),
      (∀ x, x ∈ L.geometricGroupMap.range ↔ P.source x ∈ B.leviSubgroup K) →
      (∀ j x, x ∈ (Q j).geometricGroupMap.range ↔ (g j)⁻¹ * P.target x * g j ∈ D.leviSubgroup K) →
      baseChangeBasePoint (toAlgebraicClosure F) G L.z ∈ L.geometricGroupMap.range →
      (∀ j, baseChangeBasePoint (toAlgebraicClosure F) H (Q j).z ∈ (Q j).geometricGroupMap.range) →
      ∃ (A : L.WeightMatrices B K Unit) (C : ∀ j, (Q j).WeightMatrices D K Unit)
        (V : PairedWeights (k := l) (n := n) D (↑(B.length - 1))),
        A.rep () = P.source ∧
        (∀ x, A.value () x = P.source x * P.source (rationalPoints.mapEquiv (geometricTwist α) x)) ∧
        (∀ j x, (C j).rep () x = (g j)⁻¹ * P.target x * g j) ∧
        (∀ j x, (C j).value () x = (C j).rep () x) ∧
        (∀ i, V.w (D.coordinateBlock i) = f i) ∧
        ∀ π : Kˣ, ‖(π : K)‖ < 1 → (∀ σ, Units.map (P.coeff σ).toMonoidHom π = π) →
          let X := A.chamber π (cutWeight B)
          let Y := fun j => (C j).chamber π V.w
          A.descends π ∧ (∀ j, (C j).descends π) ∧
          L.GeometricChamber X ∧ (∀ j, (Q j).GeometricChamber (Y j)) ∧
          (∀ i j q, (Q i).enters (Y i) q → (Q j).enters (Y j) q → i = j) ∧
          NormChambers N (L.enters X) (fun j => (Q j).enters (Y j))

end Langlands.Endoscopy.Classification.PrincipalCuts
