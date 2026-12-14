import Langlands.Shimura.PEL.HarrisKottwitzRegularOrder
import Langlands.Shimura.PEL.HarrisKottwitzExtendedLattice

/-! # The reference lattice under change of coefficients -/

noncomputable section
open scoped TensorProduct
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
open AlgebraInvolution hiding map_one map_mul

variable {R k L A : Type*} [CommRing R] [Field k] [Field L] [Ring A]
    [Algebra ℚ k] [Algebra ℚ L] [Algebra ℚ A] [Algebra R k]
    (O : Subring L) (i : k →ₐ[ℚ] L)

local notation "B" => (k ⊗[ℚ] A)
local notation "V" => (L ⊗[ℚ] A)
local notation "f" => (changeCoefficients (A := A) i)

variable (Λ : Submodule R (k ⊗[ℚ] A))

set_option maxHeartbeats 800000
/-- The extension of a reference lattice in the regular module. -/
def coefficientLattice : Submodule O V := extendedLattice O (f).toRingHom.toAddMonoidHom Λ

theorem coefficient_smul (a : k) (x : B) : f (a • x) = i a • f x := by
  rw [Algebra.smul_def, map_mul, changeCoefficients_scalar, Algebra.smul_def]

theorem coefficient_span : Submodule.span L (Set.range f) = ⊤ := by
  rw [eq_top_iff]
  intro x hx
  clear hx
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | tmul a b =>
    have h : f ((1 : k) ⊗ₜ[ℚ] b) ∈ Submodule.span L (Set.range f) :=
      Submodule.subset_span (Set.mem_range_self _)
    simpa only [changeCoefficients_tmul, map_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      using Submodule.smul_mem _ a h

theorem coefficient_central {x : B} (hx : ∀ y, Commute x y) (z : V) : Commute (f x) z := by
  have hz : z ∈ Submodule.span L (Set.range f) := by rw [coefficient_span]; trivial
  refine Submodule.span_induction (p := fun z _ => Commute (f x) z) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨y,rfl⟩
    exact (hx y).map f
  · exact .zero_right _
  · exact fun _ _ _ _ hu hv => hu.add_right hv
  · exact fun r _ _ hu => hu.smul_right r

theorem coefficient_right {x : B} (hx : x ∈ regularOrder Λ) :
    f x ∈ regularOrder (coefficientLattice O i Λ) := by
  intro y hy
  refine Submodule.span_induction (p := fun y _ => y * f x ∈ coefficientLattice O i Λ)
    ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨z,hz,rfl⟩
    change f z * f x ∈ _
    rw [← map_mul]
    exact extendedLattice_mem O (f).toRingHom.toAddMonoidHom Λ (hx _ hz)
  · rw [zero_mul]; exact Submodule.zero_mem _
  · intro u v _ _ hu hv
    rw [add_mul]; exact Submodule.add_mem _ hu hv
  · intro r u _ hu
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hu

/-- A trace-one element stays integral, central, and separated after extending scalars. -/
def coefficientTraceOne (σ : AlgebraInvolution ℚ A)
    (T : CentralTraceOne (regularOrder Λ) (integralAdjoint R (σ.baseChange k))) :
    CentralTraceOne (regularOrder (coefficientLattice O i Λ)) (integralAdjoint O (σ.baseChange L)) where
  t := f T.t
  mem := coefficient_right O i Λ T.mem
  central := coefficient_central i T.central
  trace := by
    change f T.t + (σ.baseChange L) (f T.t) = 1
    rw [← changeCoefficients_involution, ← map_add]
    exact (congrArg f T.trace).trans (map_one _)
  diff := Units.map (f).toRingHom.toMonoidHom T.diff
  diff_eq := by
    change f (T.diff : B) = f T.t - (σ.baseChange L) (f T.t)
    rw [← changeCoefficients_involution, ← map_sub]
    exact congrArg f T.diff_eq
  inv_mem := coefficient_right O i Λ T.inv_mem

variable (hi : ∀ r : R, i (algebraMap R k r) ∈ O) [Submodule.IsLattice k Λ]

include hi in
theorem coefficientLattice_isLattice : Submodule.IsLattice L (coefficientLattice O i Λ) :=
  ⟨extendedLattice_fg O (f).toRingHom.toAddMonoidHom Λ i.toRingHom hi (coefficient_smul i)
    (Submodule.IsLattice.fg (A := k)),
   extendedLattice_span O (f).toRingHom.toAddMonoidHom Λ i.toRingHom (coefficient_smul i)
    (coefficient_span i) (Submodule.IsLattice.span_eq_top)⟩

include hi in
theorem coefficientLattice_selfDual [IsDomain R] [IsFractionRing R k] [Module.Free R Λ]
    [FiniteDimensional k B] (ψ : LinearMap.BilinForm k B) (φ : LinearMap.BilinForm L V)
    (hcomp : ∀ x y, φ (f x) (f y) = i (ψ x y))
    (hdual : ∀ x, x ∈ Λ ↔ ∀ y ∈ Λ, ψ x y ∈ (algebraMap R k).range)
    (hψ : ψ.Nondegenerate) (halt : φ.IsAlt) (x : V) :
    x ∈ coefficientLattice O i Λ ↔
      ∀ y ∈ coefficientLattice O i Λ, φ x y ∈ (algebraMap O L).range := by
  have e (z : L) : z ∈ (algebraMap O L).range ↔ z ∈ O :=
    ⟨fun ⟨a,ha⟩ => ha ▸ a.prop, fun h => ⟨⟨z,h⟩,rfl⟩⟩
  simp only [e]
  exact extendedLattice_selfDual O (f).toRingHom.toAddMonoidHom Λ i.toRingHom hi (coefficient_smul i)
    (coefficient_span i) ψ φ hcomp hdual hψ halt x

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
