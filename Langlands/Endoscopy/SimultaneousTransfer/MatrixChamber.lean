import Langlands.Endoscopy.SimultaneousTransfer.LeviChamber
import Langlands.Group.GL.WeightRay

/-! # Geometric Levi chambers from matrix power tests -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.LeviCoordinates
open Langlands.GroupScheme GaloisPointComparison Langlands.GeneralLinear
open scoped PointInstances
universe u v r

section
variable {F : Type u} [Field F] [TopologicalSpace F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine M.X.left] {α : G ≅ G} {β : M ≅ M} {n : ℕ}

/-- A family of matrix representations detecting the Levi, with matrix values
on the twisted space that intertwine twisted and ordinary conjugation. -/
structure WeightMatrices (L : LeviCoordinates α β) (B : BlockShape n)
    (K : Type v) [NormedField K] (I : Type r) where
  rep : I → rationalPoints (geometricGroup G) →* GeneralLinear n K
  value : I → rationalPoints (geometricGroup G) → GeneralLinear n K
  conj : ∀ i x p, value i ((rationalTwist (geometricTwist α)).conj x p) =
    (rep i x)⁻¹ * value i p * rep i x
  levi : ∀ x, x ∈ L.geometricGroupMap.range ↔ ∀ i, rep i x ∈ B.leviSubgroup K

variable {L : LeviCoordinates α β} {B : BlockShape n} {K : Type v} [NormedField K]
  {I : Type r} (A : WeightMatrices L B K I)

/-- Impose both power tests in every matrix coordinate of the ambient image. -/
def WeightMatrices.chamber (π : Kˣ) (w : Fin B.length → ℤ) :
    Set (rationalPoints (geometricGroup M)) :=
  {m | ∀ i, B.WeightChamber π w (A.value i (L.geometricInclusion m))}

/-- Galois conjugation on each coordinate is given by a choice of coordinate,
a topological field embedding fixing the scale, and a block diagonal change of basis. -/
def WeightMatrices.descends (π : Kˣ) : Prop :=
  ∀ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (i : I),
    ∃ (j : I) (f : K →+* K) (g : GeneralLinear n K), IsEmbedding f ∧
      Units.map f.toMonoidHom π = π ∧ g ∈ B.leviSubgroup K ∧
      ∀ m, A.value i (L.geometricInclusion (rationalConjugate F (AlgebraicClosure F) M σ m)) =
        g⁻¹ * Matrix.GeneralLinearGroup.map f (A.value j (L.geometricInclusion m)) * g
end

/-- The geometric chamber, its diagonal and transporter tests, and eventual
membership along a central ray acting by the specified block scalars. -/
def MatrixChamberStatement : Prop :=
  ∀ {F : Type u} [Field F] [TopologicalSpace F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine M.X.left] {α : G ≅ G} {β : M ≅ M} {n : ℕ}
    {L : LeviCoordinates α β} {B : BlockShape n} {K : Type v} [NormedField K]
    {I : Type r} (A : WeightMatrices L B K I) (π : Kˣ) (w : Fin B.length → ℤ) (b : ℤ),
    ‖(π : K)‖ < 1 → 0 ≤ b → StrictAnti w → (∀ i, -b ≤ w i ∧ w i ≤ b) →
    (∀ i, -b < w i → ∃ j, i < j) → (∀ i, w i < b → ∃ j, j < i) →
    (A.descends π → L.GeometricChamber (A.chamber π w)) ∧
    (∀ m ∈ A.chamber π w, ∀ i, ∀ y ∈ B.unipotentSubgroup K,
      let x := A.value i (L.geometricInclusion m)
      Tendsto (fun k : ℕ => x ^ k * y * (x ^ k)⁻¹) atTop (𝓝 1)) ∧
    (∀ m (d : I → Fin n → Kˣ),
      (∀ i, (A.value i (L.geometricInclusion m)).val = Matrix.diagonal (fun p => (d i p : K))) →
      (m ∈ A.chamber π w ↔ ∀ i p, BlockShape.NormBand π b (w (B.coordinateBlock p)) (d i p))) ∧
    (∀ p, L.enters (A.chamber π w) p →
      ∃ x, ∀ i,
        (∀ g : GeneralLinear n K, B.WeightChamber π w (g⁻¹ * A.value i p * g) →
          (A.rep i x)⁻¹ * g ∈ B.leviSubgroup K) ∧
        ∀ d : Fin n → Kˣ, (A.value i p).val = Matrix.diagonal (fun q => (d q : K)) →
          ∃ σ : Equiv.Perm (Fin n), ∀ q, BlockShape.NormBand π b (w (B.coordinateBlock q))
            (d (σ q))) ∧
    (Finite I → ∀ (S : Set (rationalPoints (geometricGroup M)))
      (a : ℕ → rationalPoints (geometricGroup M) → rationalPoints (geometricGroup M)),
      (∀ i, IsCompact ((A.value i ∘ L.geometricInclusion) '' S)) →
      (∀ i, ∀ m ∈ S, A.value i (L.geometricInclusion m) ∈ B.leviSubgroup K) →
      (∀ k i, ∀ m ∈ S, A.value i (L.geometricInclusion (a k m)) =
        B.blockScalar K (fun j => π ^ (2 * w j)) ^ k * A.value i (L.geometricInclusion m)) →
      ∀ᶠ k in atTop, ∀ m ∈ S, a k m ∈ A.chamber (π ^ k) w)

end Langlands.Endoscopy.SimultaneousTransfer.LeviCoordinates
