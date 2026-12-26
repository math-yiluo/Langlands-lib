import Langlands.Stabilization.Local.Weighted.TwistedHeight
import Langlands.Stabilization.Local.SpectralMeasure
import Langlands.Representation.Plancherel.RationalImageLattice

/-! # A lattice presentation of the realized twisted heights -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Plancherel

/-- The integral span in standard real coordinates of dimension `n`. -/
def heightLattice (n : ℕ) : AddSubgroup (Fin n → ℝ) :=
  (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))).toAddSubgroup

def HeightLatticeLaws : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G : GroupScheme (Spec (CommRingCat.of F))),
    IsConnectedReductive G → ∀ θ : G ≅ G,
      (∃ π : Additive (rationalDiscreteValuationImage G) →ₗ[ℤ] HeightImage θ,
        Function.Surjective π ∧ ∀ g : rationalPoints G,
          π (Additive.ofMul (rationalValuationImageProjection G g)) =
            (twistedLog θ).rangeRestrict (Additive.ofMul g)) ∧
      Module.Free ℤ (HeightImage θ) ∧ Module.Finite ℤ (HeightImage θ) ∧
      let n := Module.finrank ℤ (HeightImage θ)
      Spectral.FullLattice (heightLattice n) ∧
        ∃ e : HeightImage θ ≃+ heightLattice n,
          ∀ {V : Type} [AddCommGroup V] [Module ℝ V] (f : HeightImage θ →+ V),
            ∃! L : (Fin n → ℝ) →ₗ[ℝ] V, ∀ h, L (e h).val = f h

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.HeightLatticeLaws
