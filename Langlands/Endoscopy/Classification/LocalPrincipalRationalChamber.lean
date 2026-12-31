import Langlands.Endoscopy.Classification.AubertLeviChambers
import Langlands.Endoscopy.SimultaneousTransfer.MatrixChamber

/-! # Rational chambers for matrix power tests -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open Langlands.GroupScheme Langlands.GeneralLinear SimultaneousTransfer HarmonicAnalysis
open scoped PointInstances
universe u g m v r

section
variable {F : Type u} [Field F] [TopologicalSpace F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine M.X.left] {α : G ≅ G} {β : M ≅ M}
    {U : LocalGroup.{g}} {I : LocalGroup.{m}} {θ : MulAut U.X} {τ : MulAut I.X}
    {L : LeviCoordinates α β} {n : ℕ} {B : BlockShape n} {K : Type v} [NormedField K]
    {J : Type r}

/-- The geometric point associated to a local Levi element. -/
def OrbitModel.extend (i : OrbitModel I τ β) (x : I.X) : rationalPoints (geometricGroup M) :=
  baseChangeBasePoint (toAlgebraicClosure F) M (i.e x)

/-- On rational points the matrix tests vary continuously in the Levi.
Conjugation by their values realizes a positive iterate of the radical action. -/
def RadicalMatrices (D : Descent U θ I τ) (i : OrbitModel I τ β)
    (A : L.WeightMatrices B K J) : Prop :=
  (∀ j, Continuous (fun x => A.value j (L.geometricInclusion (i.extend x)))) ∧
  (∀ j x, A.value j (L.geometricInclusion (i.extend x)) ∈ B.leviSubgroup K) ∧
  ∃ (d : ℕ) (ρ : D.chart.U →* (J → GeneralLinear n K)),
    0 < d ∧ IsEmbedding ρ ∧ (∀ u j, ρ u j ∈ B.unipotentSubgroup K) ∧
    ∀ x u j, let a := A.value j (L.geometricInclusion (i.extend x))
             ρ ((D.chart.adU x)^[d] u) j = a * ρ u j * a⁻¹
end

/-- The rational part of a geometric power chamber is a contracting chamber.
On sufficiently deep translates, it can replace the compact translated support. -/
def RationalChamberStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType M.X.hom] {α : G ≅ G} {β : M ≅ M}
    {U : LocalGroup.{g}} {I : LocalGroup.{m}} {θ : MulAut U.X} {τ : MulAut I.X}
    {D : Descent U θ I τ} {L : LeviCoordinates α β}
    {e : OrbitModel U θ α} {i : OrbitModel I τ β}
    {n : ℕ} {B : BlockShape n} {K : Type v} [NormedField K] {J : Type r}
    (A : L.WeightMatrices B K J) (π : Kˣ) (w : Fin B.length → ℤ) (b : ℤ),
    LeviModel L D e i → RadicalMatrices D i A → A.descends π →
    ‖(π : K)‖ < 1 → 0 ≤ b → StrictAnti w → (∀ j, -b ≤ w j ∧ w j ≤ b) →
    (∀ j, -b < w j → ∃ l, j < l) → (∀ j, w j < b → ∃ l, l < j) →
    (L.GeometricChamber (A.chamber π w) ∧ D.Chamber (i.chamber (A.chamber π w))) ∧
    (Finite J → ∀ (V : OpenSubgroup U.X) (φ : SchwartzBruhat I.X)
      (S : Set I.X) (z : ℕ → I.X), IsCompact S →
      (∀ k j, ∀ x ∈ S, A.value j (L.geometricInclusion (i.extend (z k * x))) =
        B.blockScalar K (fun l => π ^ (2 * w l)) ^ k * A.value j (L.geometricInclusion (i.extend x))) →
      (∀ᶠ k in atTop, D.OnRay V φ (z k) ((fun x => z k * x) '' S)) →
      ∀ᶠ k in atTop, L.GeometricChamber (A.chamber (π ^ k) w) ∧
        D.OnRay V φ (z k) (i.chamber (A.chamber (π ^ k) w)))

end Langlands.Endoscopy.Classification.PrincipalCuts
