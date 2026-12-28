import Langlands.Endoscopy.Nonstandard.NgoRealizationSteps

/-! # The full Levi stable value in ordinary orbital integrals -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open ActionOrbital

/-- Sum the ordinary orbital integrals of the lattice unit over the rational
classes, without a discriminant factor. -/
def LieSumData.unitOrbitalSum {F : Type*} [Field F] (P : LieSumData F) (m : P.Measures) : ℂ :=
  letI := Fintype.ofFinite P.C
  ∑ c, orbitalIntegral P.G (P.point c) (m.ν c) (unitTest P.U)

end Langlands.Endoscopy.Weighted

namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures

open Weighted RootInduction

universe i x y

/-- At the full Levi the only factor left outside the ordinary orbital
integrals is the half discriminant of the common toral point. -/
def FullLeviUnitSumStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {Γ : Type*} [Group Γ] [Finite Γ] {σ : Γ →* D.datum.Aut}
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {π : UnramifiedQuotient F Γ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D} {h : IsLevi D σ Set.univ}
    (U : StableLieFamily h π e) (b : RegularParameter π σ Set.univ)
    (X : ToralPoint D (SeparableClosure F)) (_ : U.Chart b X),
    U.stable b = (toralDiscriminantFactor X : ℂ) *
      (U.data b (full h)).unitOrbitalSum (U.measures b (full h))

end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures
