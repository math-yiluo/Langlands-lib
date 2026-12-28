import Langlands.Stabilization.Local.WeightedPadic.VirtualWeighted
import Langlands.Stabilization.Local.WeightedPadic.RationalDescent

/-! # Descent and Fourier series for the rational inducing orbits -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily HarmonicAnalysis Schwartz
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v r

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {L : SourceLevi X M} {e : Weighted.HeightImage M.α ≃+ Λ}
  {R : Finset B} {b : Submodule ℝ B} {C : RationalChambers L e R b}
  {O : InducedOrbit.{v,0,0} Λ (traceSpan.{u} M e)}
  (U : OrbitSource e O) (G : DescentGeometry C U.Q U.d)

namespace OrbitSource

/-- The other linear height projection in the transverse pair. -/
def other (Z : ↥(leviSpaces R G.a)) : O.lattice →+ Weighted.HeightImage (G.piece Z).Y.α :=
  (Weighted.leviHeightLinear (G.piece Z).inner.L).comp U.d.symm.toAddMonoidHom

/-- The same monomial as in the inducing orbit multiplies every face term. -/
def term {f : SchwartzBruhat (rationalPoints X.G)} (H : G.FaceData.{u} f)
    (Z : ↥(leviSpaces R G.a)) (ν : RealTorus O.lattice) : ℂ :=
  phase U.y ν * ∑ i, U.c i * H.value (U.τ i) Z ν

end OrbitSource

/-- Descent of a virtual inducing orbit followed by absolutely convergent
Fourier inversion with finite projected support on each contributing face. -/
def OrbitSeriesStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {e : Weighted.HeightImage M.α ≃+ Λ}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {b : Submodule ℝ B} {C : RationalChambers L e R b}
    {O : InducedOrbit.{v,0,0} Λ (traceSpan.{u} M e)}
    (U : OrbitSource e O) (G : DescentGeometry C U.Q U.d),
    FullLattice Λ → AdmissibleCharacter X → AdmissibleCharacter M →
    ∀ J : RationalFamily.{u} X M Λ, C.IsWeightedFamily J →
      ∀ w : traceSpan.{u} M e →ₗ[ℂ] Distribution (rationalPoints X.G),
        (∀ τ s, w (traceVector e τ s) = J τ s) →
        ∀ (f : SchwartzBruhat (rationalPoints X.G)),
          Nonempty (O.DescentSeries (fun x => w x f)) ∧
          ∀ (H : G.FaceData.{u} f) (σ : Measure (RealTorus O.lattice))
            [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ],
            let c := fun Z => torusCoefficient σ (U.term G H Z)
            (∀ Z, TorusSmooth (U.term G H Z) ∧ RapidlyDecreasing (c Z) ∧
              Summable fun y => ‖c Z y‖) ∧
            (∀ Z, G.factor Z ≠ 0 →
              (U.other G Z '' Function.support (c Z)).Finite ∧
              Function.Injective fun y => (O.q y, U.other G Z y)) ∧
            ∀ ν, w (O.induce ν) f = ∑ Z, G.factor Z * U.term G H Z ν ∧
              w (O.induce ν) f = ∑ Z, G.factor Z * ∑' y, c Z y * phase y ν

end Langlands.Stabilization.Local.WeightedPadic
