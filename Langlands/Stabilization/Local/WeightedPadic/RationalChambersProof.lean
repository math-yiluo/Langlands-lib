import Langlands.Stabilization.Local.WeightedPadic.ChamberAssembly
import Langlands.Stabilization.Local.WeightedPadic.ApartmentAlignmentProof
import Langlands.Stabilization.Local.WeightedPadic.ApartmentChamberGeometryProof
import Langlands.Stabilization.Local.WeightedPadic.LeviApartmentExtensionProof
import Langlands.Stabilization.Local.WeightedPadic.RationalApartmentMetricProof
import Langlands.Stabilization.Local.WeightedPadic.RationalFixedApartmentProof
import Langlands.Stabilization.Local.SpectralMeasureProof

/-! # Rational Levi chambers and shifts by imaginary parameters -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances
universe v r

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {L : SourceLevi X M} {e : Weighted.HeightImage M.α ≃+ Λ}
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {R : Finset B} {a : Submodule ℝ B} (C : RationalChambers L e R a)

/-- Pullback of real linear forms to the lattice, modulo periods, is continuous. -/
theorem RationalChambers.continuous_shift : Continuous C.shift := by
  apply QuotientAddGroup.continuous_mk.comp (f := fun ℓ : StrongDual ℝ a =>
    ℓ.toLinearMap.comp C.realize.toLinearMap)
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro x
  change Continuous (fun ℓ : StrongDual ℝ a => ℓ (C.realize x))
  exact continuous_id.clm_apply continuous_const

/-- Translation of the phase by a functional in chamber coordinates. -/
theorem RationalChambers.phase_shift (x : Λ) (s : RealTorus Λ) (ℓ : StrongDual ℝ a) :
    phase x (s + C.shift ℓ) = phase x s * Complex.exp ((ℓ (C.realize x.val) : ℂ) * Complex.I) := by
  rw [phase_add, shift, phase_mk]
  rfl

/-- Assemble geometric chambers with the specified height lattice and
translate the phase in arbitrary chamber coordinates. -/
theorem rationalChambers :
    RationalChambersStatement.{v,r} := by
  intro F _ _ _ _ _ X M L E _ _ Λ e hΛ
  constructor
  · obtain ⟨T, t, ht⟩ := exists_maximalSplitTorus M.G
    obtain ⟨A⟩ := (apartmentAlignment M.α M.D.reductive t ht).1
    obtain ⟨hi, ⟨B, hB, _⟩, _⟩ := leviApartmentExtension L.L t ht A
    obtain ⟨n, ⟨D⟩⟩ := rationalApartmentMetric X.α X.D.reductive X.D.finiteOrder _ hi
    obtain ⟨k, hU⟩ := rationalFixedApartment D B
    rw [hB] at hU
    obtain ⟨U⟩ := hU
    obtain ⟨P⟩ := apartmentChamberGeometry L t ht rfl A D U
    obtain ⟨C⟩ := P.geometry.nonempty_system
    exact ⟨k, U.R, apartmentCenter t U.f, ⟨C.toRationalChambers e hΛ⟩⟩
  · intro B _ _ _ R a C
    exact ⟨C.continuous_shift, C.phase_shift⟩

end Langlands.Stabilization.Local.WeightedPadic
