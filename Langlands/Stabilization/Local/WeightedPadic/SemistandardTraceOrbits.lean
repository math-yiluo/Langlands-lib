import Langlands.Stabilization.Local.WeightedPadic.TraceOrbits
import Langlands.GroupScheme.Rational.SplitTorus

/-! # A common maximal split torus for inducing representatives -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy.SimultaneousTransfer Spectral

universe u v

/-- The maximal split torus used to fix a minimal Levi in a source. -/
structure SourceApartment {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (M : SourceSpace F) where
  T : CommGroupScheme (Spec (CommRingCat.of F))
  i : T.toGrp ⟶ M.G
  maximal : IsMaximalSplitTorus i

/-- The underlying embedded Levi contains the given torus. -/
def SourceApartment.InLevi {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {M N : SourceSpace F} (A : SourceApartment M)
    (Q : SourceLevi M N) : Prop :=
  ∃ f : A.T.toGrp ⟶ N.G, f ≫ Q.L.levi ≫ Q.L.incl = A.i

/-- Retain a common maximal split torus of the ambient group in the existence
part of twisted Paley–Wiener for the virtual traces. -/
def SemistandardTraceOrbitsStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F)
    {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    (e : Weighted.HeightImage M.α ≃+ Λ), FullLattice Λ → AdmissibleCharacter M →
    ∃ (A : SourceApartment M) (O : TraceOrbits.{u} e), ∀ j, A.InLevi (O.source j).Q

#check SemistandardTraceOrbitsStatement

end Langlands.Stabilization.Local.WeightedPadic
