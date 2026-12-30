import Langlands.Endoscopy.Classification.LocalPrincipalSignedNorm

/-! # Linear norm chambers in two geometric projections -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open Langlands.GroupScheme Langlands.GeneralLinear SimultaneousTransfer
open scoped PointInstances
universe u v r

namespace LinearNorm
variable {n : ℕ} {K : Type v} [NormedField K]

/-- The second projection uses the inverse diagonal in reverse order. -/
def entries (d : Fin n → Kˣ) (i : Fin 2) (a : Fin n) : Kˣ :=
  if i = 0 then d a else (d a.rev)⁻¹

/-- Column `a` is supported on this row in projection `i`. -/
def row (σ : Equiv.Perm (Fin n)) (i : Fin 2) (a : Fin n) : Fin n :=
  if i = 0 then σ a else (σ a.rev).rev

variable {F : Type u} [Field F] [TopologicalSpace F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine M.X.left] {α : G ≅ G} {β : M ≅ M}
  {L : LeviCoordinates α β} {B : BlockShape n} (A : L.WeightMatrices B K (Fin 2))
  (p : rationalPoints (geometricGroup G))

/-- Both matrix values at the ambient point are diagonal in the chosen bases. -/
def Displays (d : Fin n → Kˣ) : Prop :=
  ∀ i, (A.value i p).val = Matrix.diagonal (fun a => (entries d i a : K))

/-- The permutation representatives carry the given point into the geometric
Levi and act by monomial matrices with the indicated column supports. -/
def Permutations : Prop :=
  ∀ σ : Equiv.Perm (Fin n), ∃ x m,
    (rationalTwist (geometricTwist α)).conj x p = L.geometricInclusion m ∧
    ∀ i a c, A.rep i x a c ≠ 0 → a = row σ i c
end LinearNorm

/-- Compare the chambers of linear blocks across the two geometric projections.
The pinned diagonal norms may agree up to a permutation. -/
def LinearNormChambersStatement : Prop :=
  ∀ {F : Type u} [Field F] [TopologicalSpace F] {K : Type v} [NormedField K]
    {G H M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine M.X.left]
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {β : M ≅ M} (N : NormData α (Iso.refl H)) {L : LeviCoordinates α β}
    {J : Type r} [Nonempty J] {U : J → GroupScheme (Spec (CommRingCat.of F))}
    [∀ j, IsAffine (U j).X.left] {Q : ∀ j, LeviCoordinates (Iso.refl H) (Iso.refl (U j))}
    {n : ℕ} {B D : BlockShape n}
    (A : L.WeightMatrices B K (Fin 2)) (C : ∀ j, (Q j).WeightMatrices D K (Fin 2))
    (π : Kˣ) (b : ℤ) (W : PairedWeights (k := .linear) (n := n) B b)
    (V : PairedWeights (k := .linear) (n := n) D b),
    ‖(π : K)‖ < 1 → 0 ≤ b →
    (∀ a, W.w (B.coordinateBlock a) = V.w (D.coordinateBlock a)) →
    let X := A.chamber π W.w
    let Y := fun j => (C j).chamber π V.w
    (∀ j m y (d e : Fin n → Kˣ),
      LinearNorm.Displays A (L.geometricInclusion m) d →
      LinearNorm.Displays (C j) ((Q j).geometricInclusion y) e →
      (∀ a, ‖(d a : K)‖ = ‖(e a : K)‖) → (m ∈ X ↔ y ∈ Y j)) ∧
    ((∀ t, let p := N.chart.sourceT t * N.chart.e
           let q := N.chart.targetT (N.chart.ξPoints t) * N.chart.e'
           ∃ d : Fin n → Kˣ, LinearNorm.Displays A p d ∧ LinearNorm.Permutations A p ∧
             ∀ j, ∃ (e : Fin n → Kˣ) (ρ : Equiv.Perm (Fin n)),
               LinearNorm.Displays (C j) q e ∧ LinearNorm.Permutations (C j) q ∧
               ∀ a, ‖(d a : K)‖ = ‖(e (ρ a) : K)‖) →
      NormChambers N (L.enters X) (fun j => (Q j).enters (Y j)))

end Langlands.Endoscopy.Classification.PrincipalCuts
