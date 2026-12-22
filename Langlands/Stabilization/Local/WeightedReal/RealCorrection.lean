import Langlands.Stabilization.Local.WeightedReal.Equisingular
import Langlands.Stabilization.Local.WeightedReal.RootComparison
import Langlands.Stabilization.Local.Weighted.RootIntervalsStatement
import Langlands.GroupScheme.MatrixRepresentationRationalPoints

/-! # Real correction factors from the complex rank-one calculations -/

noncomputable section

open CategoryTheory AlgebraicGeometry Classical
open Langlands.GroupScheme Langlands.Endoscopy Langlands.GMFamily
open Langlands.Stabilization.Local.Weighted SimultaneousTransfer
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

variable {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
  {D : LeviChart θ τ} {p : rationalPoints M}

/-- The commuting Jordan factors and the inclusion of their neutral
semisimple centralizers. -/
structure RealJordan (D : LeviChart θ τ) (p : rationalPoints M) where
  s : rationalPoints M
  levi : SemisimpleModel τ s
  ambient : SemisimpleModel θ (D.point s)
  j : identityComponent levi.Z ⟶ identityComponent ambient.Z
  commutes : j ≫ identityComponentι ambient.Z ≫ ambient.i =
    identityComponentι levi.Z ≫ levi.i ≫ D.j
  u : rationalPoints (identityComponent levi.Z)
  unipotent : ∀ (n : ℕ) (ρ : MatrixRepresentation M (Fin n)),
    IsNilpotent ((ρ.rationalMatrix (rationalPoints.map (identityComponentι levi.Z ≫ levi.i) u) :
      Matrix (Fin n) (Fin n) ℝ) - 1)
  jordan : p = rationalPoints.map (identityComponentι levi.Z ≫ levi.i) u * s

namespace RealJordan

variable (J : RealJordan D p)

/-- The geometric test object over the real base. -/
abbrev complexTest : Over (Spec (CommRingCat.of ℝ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)))

/-- Complex points of the connected centralizer in the ambient group. -/
abbrev complexGroup := complexTest ⟶ (identityComponent J.ambient.Z).X

/-- Image of the complex points of the connected Levi centralizer. -/
def complexLevi : Subgroup J.complexGroup := (SubgroupFunctor.range J.j).carrier complexTest

/-- The unipotent factor in this subgroup. -/
def complexUnipotent : J.complexLevi :=
  let u := (identityComponent J.levi.Z).constantPoint J.u complexTest
  ⟨u ≫ J.j.hom.hom, u, rfl⟩

end RealJordan

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

/-- Root and representation coordinates for the Jordan decomposition. `B` is
for the real split centre of the Levi centralizer and `b` for the twisted
Levi split component. The rank-one tests are over the splitting field. -/
structure RealCorrection (D : LeviChart θ τ) (p : rationalPoints M)
    (R : Finset E) (a : Submodule ℝ E) where
  J : RealJordan D p
  F : Type
  [norm : NormedAddCommGroup F]
  [inner : InnerProductSpace ℝ F]
  [finite : FiniteDimensional ℝ F]
  roots : Finset F
  nonzero : 0 ∉ roots
  U : F → Subgroup J.complexGroup
  V : ↥roots → Type
  [normV : ∀ β, NormedAddCommGroup (V β)]
  [spaceV : ∀ β, NormedSpace ℂ (V β)]
  [finiteV : ∀ β, FiniteDimensional ℂ (V β)]
  tests : ∀ β : roots, RankOneTest ℂ (multipleGroup J.complexLevi roots U β.val) F (V β)
  B : Submodule ℝ F
  b : Submodule ℝ B
  coord : a ≃ₗᵢ[ℝ] b
  restrict : ∀ β ∈ restrictedRoots B roots, restrictedRoot b β ≠ 0 →
    coord.symm (restrictedRoot b β) ∈ restrictedRoots a R

attribute [instance] RealCorrection.norm RealCorrection.inner RealCorrection.finite
  RealCorrection.normV RealCorrection.spaceV RealCorrection.finiteV

namespace RealCorrection

variable (C : RealCorrection D p R a)

/-- The split rank-one pole vectors, one calculation in each multiple group. -/
def leading : C.F → C.F := rankOneLeading C.J.complexLevi C.roots C.U C.tests C.J.complexUnipotent

/-- All nonzero roots of the split centre over the reals. -/
def realRoots : Finset C.B := (restrictedRoots C.B C.roots).erase 0

/-- MW II.1.3(1), summing the indivisible geometric pole vectors that
restrict to positive multiples of the given indivisible real root. -/
def arthurVector (β : C.B) : C.B :=
  ∑ δ ∈ positiveMultiples C.realRoots β,
    projectedRho C.B (indivisibleRoots C.roots) C.leading δ

/-- MW II.1.4(1), subtracting higher multiples before descent to the reals. -/
def modifiedVector : C.B → C.B := projectedRho C.B C.roots (splitRho C.roots C.leading)

/-- Sum a vector system above a twisted restricted root. -/
def descendVector (T : Finset C.B) (ρ : C.B → C.B) (α : a) : a :=
  C.coord.symm (projectedRho C.b T ρ (C.coord α))

/-- Original coefficient at each twisted restricted root, with all exponents
of the same base combined. -/
def original : a → a := C.descendVector (indivisibleRoots C.realRoots) C.arthurVector

/-- Modified coefficient, using every real centralizer root. -/
def modified : a → a := C.descendVector C.realRoots C.modifiedVector

/-- The original chamber product in the real logarithmic chart. -/
def arthurFamily (H : a) := correctionFamily a C.original (expRootBase H)

/-- The modified chamber product in the same chart. -/
def mwFamily (H : a) := correctionFamily a C.modified (expRootBase H)

end RealCorrection

#check RealCorrection.mwFamily

end Langlands.Stabilization.Local.WeightedReal
