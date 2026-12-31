import Langlands.Stabilization.Local.WeightedPadic.StandardIntertwining
import Langlands.Stabilization.Local.InductionKernel

/-! # Trace of an operator acting on the values of induced sections -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

/-- Trace through the twisted normalized constant term, with endomorphisms
compatible under evaluation on the compact subgroup. -/
def PointwiseTraceStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    (L : SourceLevi X M) (f : SchwartzBruhat (rationalPoints X.G)),
    ∃ J : OpenSubgroup (rationalPoints X.G), ∀ N : OpenSubgroup (rationalPoints X.G), N ≤ J →
    ∀ {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
      (e : Weighted.HeightImage M.α ≃+ Λ) (π : TemperedOmega.{u} M) R P,
    FullLattice Λ → AdmissibleCharacter X → SameRestriction L e π R → Induces L e π R P →
    ∀ g : SchwartzBruhat (rationalPoints M.G), (∀ m, g m = L.L.chart.constant X.D.ω f m) →
    ∀ {H V : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
      [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (i : H →ₗ[ℂ] sections L e π 0) (U : sections L e π 0 →ₗ[ℂ] H)
      (j : V →ₗ[ℂ] π.π) (W : π.π →ₗ[ℂ] V),
    FixedBlock L e π N i → (P.integrated X.D.dg 0 f).val = i.comp U → Function.Injective j →
    (Hecke.integratedAction M.D.dg π.π.representation π.admissible.1 g).comp π.A.toLinearMap =
      j.comp W →
    ∀ (T : Module.End ℂ H) (T' : Module.End ℂ V) (q : L.L.chart.K → H →ₗ[ℂ] V),
    (∀ k x, (i x).val k.val = j (q k x)) → (∀ k x, q k (T x) = T' (q k x)) →
      LinearMap.trace ℂ H (T.comp (U.comp i)) = LinearMap.trace ℂ V (T'.comp (W.comp j))

#check PointwiseTraceStatement

end Langlands.Stabilization.Local.WeightedPadic
