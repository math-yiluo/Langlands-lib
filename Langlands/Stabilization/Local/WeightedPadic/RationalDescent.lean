import Langlands.Stabilization.Local.WeightedPadic.CentralVanishing
import Langlands.Stabilization.Local.WeightedPadic.DescentGeometry

/-! # Weighted descent under normalized twisted induction -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily HarmonicAnalysis
open TraceFormula.Ordinary.WeightedCharacter
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v w r

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M N : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {D : Type w} [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {L : SourceLevi X M} {e : Weighted.HeightImage M.α ≃+ Λ}
  {Q : SourceLevi M N} {d : Weighted.HeightImage N.α ≃+ Γ}
  {R : Finset B} {b : Submodule ℝ B} {C : RationalChambers L e R b}
  (G : DescentGeometry C Q d)

namespace DescentGeometry

/-- The same test is restricted by the normalized constant term for each face. -/
structure FaceData (f : SchwartzBruhat (rationalPoints X.G)) where
  test : ∀ Z, SchwartzBruhat (rationalPoints (G.piece Z).Y.G)
  constant : ∀ Z y, test Z y = (G.piece Z).outer.L.chart.constant X.D.ω f y
  family : ∀ Z, RationalFamily.{u} (G.piece Z).Y N Γ
  weighted : ∀ Z, (G.piece Z).system.IsWeightedFamily (family Z)

/-- The determinant factor for the ordered pair of intermediate Levi spaces. -/
def factor (Z : ↥(leviSpaces R G.a)) : ℂ := dDescent b (centralSpace R) G.a Z.val

variable {G} {f : SchwartzBruhat (rationalPoints X.G)}

def FaceData.value (H : G.FaceData.{u} f) (τ : TemperedOmega.{u} N)
    (Z : ↥(leviSpaces R G.a)) (ν : RealTorus Γ) : ℂ := H.family Z τ ν (H.test Z)

end DescentGeometry

/-- The inducing family has the ordinary trace of normalized induction at
all imaginary parameters, with the origin of the induced space fixed. -/
def RealizesInduction (τ : TemperedOmega.{u} N)
    (I : InducedAction Γ (rationalPoints M.G) (sections Q d τ 0))
    (πM : RealTorus Γ → TemperedOmega.{u} M) : Prop :=
  ∀ ν, (πM ν).trace = BaseChange.twistedDistribution M.D.dg (I.ρ ν) (I.admissible ν) (I.origin ν)

/-- The induced weighted trace and the relative weights of the same family
of chamber germs, followed by the determinant sum at every parameter. -/
def RationalDescentStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M N : SourceSpace F}
    {L : SourceLevi X M} {Q : SourceLevi M N}
    {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {D : Type w} [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}
    {e : Weighted.HeightImage M.α ≃+ Λ} {d : Weighted.HeightImage N.α ≃+ Γ}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {b : Submodule ℝ B} {C : RationalChambers L e R b}
    (G : DescentGeometry C Q d),
    FullLattice Λ → FullLattice Γ → UnitaryCharacter X →
    (∀ f, Nonempty (G.FaceData.{u} f)) ∧
    (∀ τ : TemperedOmega.{u} N, ∃ R₀ I, SameRestriction Q d τ R₀ ∧ Induces Q d τ R₀ I) ∧
    ∀ (τ : TemperedOmega.{u} N) R₀ I, SameRestriction Q d τ R₀ → Induces Q d τ R₀ I →
      (∃ πM, RealizesInduction τ I πM) ∧
      ∀ πM, RealizesInduction τ I πM → ∀ J : RationalFamily.{u} X M Λ, C.IsWeightedFamily J →
        ∀ f (H : G.FaceData.{u} f),
          (∃ S : Set (RealTorus Γ), Dense S ∧ ∀ ν ∈ S,
            ∃ c : Finset B → StrongDual ℝ G.a → ℂ, IsFamilyGerm R G.a c ∧
              HasWeight R b (inducedFamily R b G.a c) (J (πM ν) 0 f) ∧
              ∀ Z, G.factor Z ≠ 0 → faceWeight R G.a c (G.piece Z).S = H.value τ Z ν) ∧
          ∀ ν, J (πM ν) 0 f = ∑ Z, G.factor Z * H.value τ Z ν

end Langlands.Stabilization.Local.WeightedPadic
