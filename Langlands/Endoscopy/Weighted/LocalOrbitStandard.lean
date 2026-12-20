import Langlands.Endoscopy.Weighted.LocalLieFamily

/-! # Largest compact subgroups and measures at fixed orbit representatives -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open GroupScheme Nonstandard
open scoped ValuativeRel

universe u

/-- For any choice of orbit representatives of a regular pinned parameter
there is exactly one compatible system of measures with compact mass one. -/
def LocalOrbitStandardStatement {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (C : LocalLevi π ρ S) (e : V ≃ₗ[ℝ] RealCocharacters D)
    (h : Function.Bijective (LeviHeight.eval C.P C.L ρ e))
    (c : C.P.base.support → ℤ) (r : KostantRootMaps C.P.toSplitPinning c)
    (X : ToralPoint D (SeparableClosure F)) (y : RationalLie.Space C.M)
    (O : LocalOrbit C.i y) : Prop :=
  RationalPinned.Represents π ρ C.P C.L r y X →
  ∃! m : (C.data e h O).Measures, m.Standard

end Langlands.Endoscopy.Weighted
