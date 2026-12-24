import Langlands.Endoscopy.MW.KLeviCoords

/-! # Galois descent of the restricted geometric identifications -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.MW
namespace KLeviSpace
variable {K : KSpace} (L : KLeviSpace K) (i j : L.support)

abbrev Geo := barSpec ℝ ⟶ (L.part i).M.X

/-- A geometric comparison of the chosen components with its correction. -/
structure Comparison where
  g : K.GeomPoints i.val
  matchesPair : K.Matches i.val j.val (L.part i).toParabolicPair (L.part j).toParabolicPair g
  e : LocalGroupIso (L.part j).M (L.part i).M (barSpec ℝ)
  s : L.Geo i
  restricts : L.Restricts i j g e s

namespace Comparison
variable {L i j} (C : L.Comparison i j)

/-- The projection of the corrected cocycle in the ambient group. -/
def ambient (σ : Gamma) : K.GeomPoints i.val :=
  C.g * (K.family.component i.val).project (K.frame.u i.val j.val σ) * (galArrow σ ≫ C.g)⁻¹

/-- Descent equations on the Levi group and its twisted space. -/
def Descent (c : Gamma → L.Geo i) : Prop :=
  (∀ σ, c σ ≫ (L.part i).m.hom.hom = C.ambient σ) ∧
  IsLocallyConstant c ∧ (∀ σ τ, c (σ * τ) = c σ * (galArrow σ ≫ c τ)) ∧
  (∀ (σ : Gamma) (T : RealTest) (a : T ⟶ barSpec ℝ) (x : T ⟶ (L.part j).M.X),
    C.e.toFun a x = (a ≫ c σ) * C.e.toFun (a ≫ galArrow σ) x * (a ≫ c σ)⁻¹) ∧
  ∀ σ, C.s * (c σ ≫ (L.part i).origin.actM.hom.hom.hom) = c σ * (galArrow σ ≫ C.s)

/-- Changing the correcting point conjugates the two identifications and
changes the cocycle by the same Levi coboundary. -/
def Change (D : L.Comparison i j) (c d : Gamma → L.Geo i) (m : L.Geo i) : Prop :=
  D.g = (m ≫ (L.part i).m.hom.hom) * C.g ∧
  (∀ σ, d σ = m * c σ * (galArrow σ ≫ m)⁻¹) ∧
  (∀ (T : RealTest) (a : T ⟶ barSpec ℝ) (x : T ⟶ (L.part j).M.X),
    D.e.toFun a x = (a ≫ m) * C.e.toFun a x * (a ≫ m)⁻¹) ∧
  D.s = m * C.s * (m ≫ (L.part i).origin.actM.hom.hom.hom)⁻¹

end Comparison
end KLeviSpace

/-- The projected Levi cocycles exist, are fixed in cohomology under the
twist, and distinguish components independently of the corrections. -/
def KLeviDescentStatement : Prop :=
  ∀ (K : KSpace) (L : KLeviSpace K) (i j : L.support),
    Nonempty (L.Comparison i j) ∧
    (∀ C : L.Comparison i j, ∃! c, C.Descent c) ∧
    (∀ (C D : L.Comparison i j) (c d : Gamma → L.Geo i), C.Descent c → D.Descent d →
      ∃! m, C.Change D c d m) ∧
    ∀ (k : L.support) (C : L.Comparison i j) (D : L.Comparison i k) (c d : Gamma → L.Geo i),
      C.Descent c → D.Descent d → (j = k ↔ ∃ m : L.Geo i, ∀ σ, d σ = m * c σ * (galArrow σ ≫ m)⁻¹)

end Langlands.Endoscopy.MW
