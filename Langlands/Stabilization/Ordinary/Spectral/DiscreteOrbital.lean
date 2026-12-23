import Langlands.Stabilization.Ordinary.Spectral.DiscreteDomain
import Langlands.Stabilization.Ordinary.Spectral.DiscreteTransfer
import Langlands.Stabilization.Geometric.OrbitalNormalizations

/-! Stable orbital sums on the restrictions of transfer tensors. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1400000

open scoped Classical
open Langlands.Global Langlands.Endoscopy.Global Langlands.TraceFormula.Ordinary
open Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral

universe w
variable {F : Type} [Field F] [NumberField F]

namespace DiscreteDomain

variable {G : GlobalKGroup F} {D : DiscreteSystem.{w} G} (L : D.Level)

/-- Geometric tests and orbital distributions at the same level. The map to
functions on the height domain is fixed by the place coordinates. -/
structure Model where
  tests : GeometricTests D.ζ L.V
  mem : ∀ f, geometric L f ∈ tests.space
  basis : DistributionBasis D.ζ L.V tests

namespace Model

variable {L} (M : Model L)

def realize : L.Tests →ₗ[ℂ] M.tests.space := (geometric L).codRestrict _ M.mem

theorem realize_apply (f : L.Tests) (i : G.Index) (x : D.Z.domain L.V (G.indices L.V i)) :
    (M.realize f).val ⟨G.indices L.V i, x⟩ = (f i).val (localPoint L i x) :=
  geometric_apply L f i x

/-- The inverse image of the geometric stably null space. -/
def unstable : Submodule ℂ L.Tests := M.basis.stablyNull.comap M.realize

theorem mem_unstable (hr : M.basis.stablyNull = M.basis.regularStableKernel) (f : L.Tests) :
    f ∈ M.unstable ↔ ∀ δ, M.basis.regularStableSum δ (M.realize f) = 0 := by
  change M.realize f ∈ M.basis.stablyNull ↔ _
  rw [hr, M.basis.mem_regularStableKernel]

end Model
end DiscreteDomain

namespace DiscreteInduction.Restrictions

open ProjectedTransfer DiscreteDomain

variable {S : Setting F} {d : S.Datum} {R : Realization d}
  {D : DiscreteSystem.{w} S.G} {T : TransferSetup R D.ζ} {P : TransferData T}
  {H : GlobalKGroup F} {D' : DiscreteSystem.{w} H}
  (A : Restrictions P D') (i : A.I) (M : Model (A.targetLevel i))

/-- Only rows that factor on the projected source side are selected. -/
def rowSpan : Submodule ℂ (T.target.At (A.places i) →ₗ[ℂ] ℂ) :=
  Submodule.span ℂ (targetRow P (A.places i) '' A.rows i)

theorem null_iff_rowSpan (g : T.target.At (A.places i)) :
    A.Null i g ↔ ∀ φ ∈ A.rowSpan i, φ g = 0 := by
  let ev := LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) g
  change A.Null i g ↔ A.rowSpan i ≤ LinearMap.ker ev
  rw [rowSpan, Submodule.span_le]
  constructor
  · rintro hg _ ⟨r, hr, rfl⟩
    exact hg r hr
  · exact fun h r hr => h ⟨r, hr, rfl⟩

/-- Restrict a target tensor, then evaluate a regular stable orbital sum
in the geometric basis. -/
def orbitalRow (δ : D'.ζ.RegularStableClass (A.targetLevel i).V) :
    T.target.At (A.places i) →ₗ[ℂ] ℂ :=
  (M.basis.regularStableSum δ).comp (M.realize.comp (A.target i).atLevel)

def Compares : Prop := ∀ δ, A.orbitalRow i M δ ∈ A.rowSpan i

theorem unstable_of_null (hr : M.basis.stablyNull = M.basis.regularStableKernel)
    (hc : A.Compares i M) (g : T.target.At (A.places i)) (hg : A.Null i g) :
    (A.target i).atLevel g ∈ M.unstable :=
  (M.mem_unstable hr _).mpr fun δ => (A.null_iff_rowSpan i g).mp hg _ (hc δ)

/-- A comparison of sums of orbital integrals on elementary tensors suffices.
The common measure ratio can depend on the stable class. -/
theorem compares_of_integrals (N : M.basis.RegularNormalization)
    (h : ∀ δ, ∃ φ ∈ A.rowSpan i, ∀ f : ∀ b : ↥(blocks (A.places i)), T.target.Local b.val,
      (∑ c, (N.lifts δ).value c (M.realize ((A.target i).atLevel (PiTensorProduct.tprod ℂ f)))) =
        φ (PiTensorProduct.tprod ℂ f)) : A.Compares i M := by
  intro δ
  obtain ⟨φ, hφ, he⟩ := h δ
  obtain ⟨a, ha⟩ := DistributionBasis.CommonRatio.value M.basis _ (N.ratio δ)
  have hprod (f : ∀ b : ↥(blocks (A.places i)), T.target.Local b.val) :
      ((a : ℂ) • A.orbitalRow i M δ) (PiTensorProduct.tprod ℂ f) = φ (PiTensorProduct.tprod ℂ f) := by
    rw [← he f, LinearMap.smul_apply, smul_eq_mul, orbitalRow, LinearMap.comp_apply,
      LinearMap.comp_apply, DistributionBasis.regularStableSum, LinearMap.sum_apply,
      ← Finset.sum_attach δ.orbits, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => (ha c _).symm
  have eq : (a : ℂ) • A.orbitalRow i M δ = φ := by
    ext g
    exact hprod g
  have hm := (A.rowSpan i).smul_mem (a : ℂ)⁻¹ hφ
  rwa [← eq, inv_smul_smul₀ (Units.ne_zero a)] at hm

end DiscreteInduction.Restrictions
end Langlands.Stabilization.Ordinary.Spectral
