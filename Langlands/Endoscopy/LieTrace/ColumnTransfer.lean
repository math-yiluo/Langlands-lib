import Langlands.Endoscopy.LieTrace.Transfer

/-! Passing from comparisons of weighted Fourier columns to simultaneous matching. -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u v

section
variable {F : Type u} [Field F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]

/-- A common compact set meets all the rational orbits in the family. -/
def BoundedOrbits (C : Set (Space G)) [TopologicalSpace (Space G)] : Prop :=
  ∃ K : Set (Space G), IsCompact K ∧ ∀ x ∈ C, ∃ g : rationalPoints G, g • x ∈ K

/-- A family of finite weighted sums. Row indices may include the choice of transversal. -/
structure OrbitalRows (I : Type v) where
  n : I → ℕ
  point : ∀ i, Fin (n i) → Space G
  weight : ∀ i, Fin (n i) → ℂ
end

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {ψ : UnitaryAdditiveCharacter F} {I : Type v}

/-- The simultaneous image on a bounded family of orbits, with no weights or sums yet. -/
def HasColumnSpan (P : Kernel G ψ) : Prop :=
  ∀ C : Set (Space G), BoundedOrbits G C →
    Set.range (fun f : SchwartzBruhat (Space G) => fun x : C => P.J x.val f) =
      (Submodule.span ℂ ((fun z => fun x : C => P.iHat x.val z) '' {z | Regular G z}) :
        Set (C → ℂ))

namespace OrbitalRows
variable (A : OrbitalRows G I) (B : OrbitalRows H I)

/-- All points needed on the rows in `s`. -/
def points (s : Set I) : Set (Space G) :=
  {x | ∃ i ∈ s, ∃ j, A.point i j = x}

/-- The vector of test values summed with the row weights. -/
def values (P : Kernel G ψ) (f : SchwartzBruhat (Space G)) (i : I) : ℂ :=
  ∑ j, A.weight i j * P.J (A.point i j) f

/-- The vector of Fourier kernel values with the same row weights. -/
def column (P : Kernel G ψ) (z : Space G) (i : I) : ℂ :=
  ∑ j, A.weight i j * P.iHat (A.point i j) z

/-- Every source column belongs to the linear span of target columns on the full set of rows. -/
def Compares (P : Kernel G ψ) (Q : Kernel H ψ) : Prop :=
  ∀ z, Regular G z → A.column P z ∈
    Submodule.span ℂ (B.column Q '' {w | Regular H w})

/-- Enclose all rows meeting a compact source support in a set of rows bounded on both
sides, recognizable on the target by a single clopen set along entire rational orbits. -/
def AdmitsCutoffs : Prop :=
  ∀ K : Set (Space G), IsCompact K → ∃ (s : Set I) (U : Set (Space H)), IsClopen U ∧
    BoundedOrbits G (A.points s) ∧ BoundedOrbits H (B.points s) ∧
    (∀ i j (g : rationalPoints G), g • A.point i j ∈ K → i ∈ s) ∧
    ∀ i j (g : rationalPoints H), g • B.point i j ∈ U ↔ i ∈ s
end OrbitalRows
end

/-- A finite linear comparison at each regular frequency suffices for one matching test. -/
def ColumnTransferStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    {ψ : UnitaryAdditiveCharacter F} {I : Type v} (P : Kernel G ψ) (Q : Kernel H ψ)
    (A : OrbitalRows G I) (B : OrbitalRows H I),
    HasColumnSpan P → HasColumnSpan Q → A.Compares B P Q → A.AdmitsCutoffs B →
      ∀ f, ∃ h, A.values P f = B.values Q h

end Langlands.Endoscopy.LieTrace
