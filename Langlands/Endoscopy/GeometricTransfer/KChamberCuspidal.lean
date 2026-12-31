import Langlands.Endoscopy.GeometricTransfer.ArchCuspidalRestriction
import Langlands.Endoscopy.GeometricTransfer.ArchLevi
import Langlands.Endoscopy.GeometricTransfer.ChamberJumps
import Langlands.Endoscopy.GeometricTransfer.ChamberTorusImage
import Langlands.Endoscopy.GeometricTransfer.KChamberAssembly

/-! # Local cuspidality for finite unions of real stable semisimple classes -/

noncomputable section
open Set
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RealStable
open ArchOrbital Chamber
open scoped Classes
variable {Y : RealStable} {U : Set Y.points}

namespace Classes
variable (B : Y.Classes U)

/-- Semisimple parameter on the auxiliary group, using the same stable class
coordinates as the chamber partition. -/
def parameter : Parameter Y.orbital B.Q :=
  ArchIntegrals.stableParameter Y.S Y.W Y.k Y.T B.target.value B.target.continuous
    B.target.smooth B.target.invariant B.target.constant

theorem parameter_locus : B.parameter.point ⁻¹' B.values = Y.locus U := by
  rw [locus, ← B.target.jordan.preimage B.target.mem]
  rfl

end Classes

namespace Chambers
attribute [local instance] Presentation.finite Presentation.dim Presentation.add
  Presentation.moduleE Presentation.uniform Presentation.t1 Presentation.uniformAdd
  Presentation.smul Presentation.countable Presentation.complete Presentation.fi
  Presentation.norm Presentation.space Presentation.fd ProperRestrictions.top
variable (P : Y.Chambers U)

/-- A single system of lower restrictions and elliptic torus realization,
with the sector, wall and ray data for each class. -/
structure CuspCharts where
  R : ProperRestrictions.{0,0,0,0} P.classes.parameter
  lower : ∀ j, Set (R.param j)
  finite : ∀ j, (lower j).Finite
  up : ∀ j, MapsTo (R.restriction j).up (lower j) P.classes.values
  tori : EllipticTori.{0,0,0,0,0} Y.orbital
  image : tori.Realizes R.cusp
  family : ∀ i, EllipticFamily (P.chart i).charts
  [dim : ∀ i j, FiniteDimensional ℝ ((family i).piece j).base.E]
  sectors : ∀ i j, ((family i).piece j).Sectors
  jump : ∀ i j, (family i).Jump (sectors i j)
  patch : ∀ i j, ((family i).piece j).Patch tori R.cusp
  rays : ∀ i, R.LowerRays lower (family i)
  rows : ∀ i, ∀ a ∈ ⋃ j, (R.restriction j).indices,
    Continuous (Y.orbital.tests.eval a ∘ (P.chart i).stage)

namespace CuspCharts
attribute [local instance] dim
variable {P} (B : P.CuspCharts)

/-- Every test annihilated locally by the proper restrictions has a global
cuspidal representative at any one of the prescribed classes. -/
theorem representative (i : P.classes.values) {x : Y.SI} (hx : x ∈ B.R.localCusp B.lower) :
    ∃ y ∈ B.R.cusp, Y.orbital.localize (Y.locus (P.classes.piece i)) y =
      Y.orbital.localize (Y.locus (P.classes.piece i)) x := by
  have flat := B.R.flatOutside B.lower (B.family i) (B.rays i) hx
  have common := (B.family i).common (B.sectors i) (B.jump i) x flat
  exact (B.family i).realize (P.chart i).atlas (P.chart i).parameter
    (MultiplierSubspace.of_rows _ B.R.rows (B.rows i))
    (fun j => ((B.patch i j).smoothLifts B.image).polynomial) common flat

/-- The two descriptions of localized stable cuspidality coincide, including
when the prescribed union is empty. -/
theorem localized : B.R.cusp ⊔ LinearMap.ker P.coefficients.model.loc =
    B.R.localCusp B.lower := by
  have ker : LinearMap.ker P.coefficients.model.loc = Y.orbital.germKernel (Y.locus U) := by
    ext x
    exact Submodule.Quotient.mk_eq_zero _
  rw [ker]
  refine le_antisymm (sup_le (B.R.cusp_le _) ?_) ?_
  · rw [← P.classes.parameter_locus]
    exact B.R.kernel_le _ (Set.toFinite _) B.finite B.up
  · have part : Y.orbital.GermPartition (Y.locus U)
        (fun i => Y.locus (P.classes.piece i)) :=
      P.classes.target.stablePartition Y.k Y.T
    rw [part.sup_germKernel B.R.definedByRows]
    refine le_iInf fun i x hx => ?_
    obtain ⟨y, hy, he⟩ := B.representative i hx
    exact Submodule.mem_sup.mpr ⟨y, hy, x - y, (Submodule.Quotient.eq _).mp he.symm,
      by rw [add_comm, sub_add_cancel]⟩

end CuspCharts
end Chambers
end Langlands.Endoscopy.GeometricTransfer.RealStable
