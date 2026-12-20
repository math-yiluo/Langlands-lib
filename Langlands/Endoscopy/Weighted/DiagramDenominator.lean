import Langlands.Endoscopy.Weighted.DiagramSignResidue
import Langlands.Endoscopy.Weighted.RootSignUnit

/-! # Signed denominators on a diagram torus -/


noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard CharZeroLocalField
open LocalGalois LocalGalois.Separable

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
private local instance : NontriviallyNormedField F := localNormedField F
private local instance : IsUltrametricDist F := localNormedField_ultrametric F
private local instance : CompleteSpace F := localNormedField_complete F

namespace DiagramRootChart
variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {K : Type} [NormedField K] [Algebra F K] [FiniteDimensional F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S} {i : R.Index}
open RootCharacter
variable {γ₀ : D'.X →+ Additive Kˣ} (hr : DiagramGroupRegular C γ₀)
  (hK : ∀ z : K, ‖z‖ = spectralNorm F K z)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hr in
theorem Symmetric.involution_ne_one (h : R.Symmetric i) : h.reverses.involution ≠ 1 := by
  intro he
  have ht : R.Reverses i 1 := h.reverses.of_eq fun x => by
    change (x : K) = (h.reverses.involution x : K)
    rw [he, AlgEquiv.one_apply]
  have hz : (R.orbit i).χ = 0 := by
    apply C.character_ext
    intro y
    have hy := ht y
    rw [inv_one, map_one, Module.End.one_apply] at hy
    rw [(R.orbit i).norm.on_fixed C, map_zero, LinearMap.zero_apply]
    have h0 : diagramRestriction C (R.orbit i).α y = 0 := by omega
    rw [h0, mul_zero]
  exact (R.orbit i).ne_one hr (by rw [hz, map_zero]; rfl)

omit [FiniteDimensional F K] in
include hK in
theorem spectral_root (i : R.Index) (x : R.rootField i) :
    ‖x‖ = spectralNorm F (R.rootField i) x :=
  (hK x).trans (spectralNorm.eq_of_tower (K := F) (L := K) x).symm

variable (R) in
open scoped Classical in
/-- The common signed denominator before the differential and doubling adjustments. -/
def signedDenominator (i : R.Index) : (R.rootField i)ˣ :=
  if h : R.Symmetric i then
    signed (spectral_root hK i) h.reverses.involution h.involutive (h.involution_ne_one hr)
  else 1

variable (R)

theorem signedDenominator_sign (i : R.Index) (h : R.Symmetric i) :
    h.signAut (R.signedDenominator hr hK i) = -(R.signedDenominator hr hK i : R.rootField i) := by
  rw [signedDenominator, dite_eq_left h]
  exact signed_sign _ _ _ _

variable [Normal F K] [Algebra K (SeparableClosure F)] [IsScalarTower F K (SeparableClosure F)]

theorem signedDenominator_unit (i : R.Index) (hn : ¬R.InertiaSymmetric i) :
    ‖(R.signedDenominator hr hK i : R.rootField i)‖ = 1 := by
  rw [signedDenominator]
  split
  · rename_i h
    exact signed_unit _ _ _ _ (fun he => hn (h.signResidue_eq_one.mp he))
  · simp

open scoped Classical in
/-- The representatives whose two signs are conjugate under inertia. -/
def inertiaIndices := Finset.univ.filter fun i => R.InertiaSymmetric i

variable {R} [CharZero F] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime] (hp : ‖(p : K)‖ < 1) (ho : 2 < p)

namespace NormCharacters
variable (N : NormCharacters R) (e : ∀ i, N.Extension i)
  (s : D.Y →+ Additive ℂˣ) (a b : ∀ i, (R.rootField i)ˣ)

include hK hp ho in
theorem ramified_iff (i : R.Index) :
    i ∈ ramifiedRootIndices (N.roots e s a b).factor ↔ R.InertiaSymmetric i := by
  refine ⟨N.inertia_of_mem_ramified e s a b (N.fixed_unit_norm hK hp ho) i, fun hi => ?_⟩
  have h : R.Symmetric i := by
    obtain ⟨σ, _, hσ⟩ := hi
    exact ⟨_, hσ⟩
  have hσ : h.reverses.involution ∈ inertia F (R.rootField i) := h.signResidue_eq_one.mpr hi
  have : Finite (ResidueField (extensionIntegers F (R.rootField i))) :=
    ResidueField.finite_of_finite (localResidue_finite F)
  have h2 : ‖(2 : R.rootField i)‖ = 1 := by
    have ht : ‖(2 : K)‖ = 1 := by
      simpa using norm_natCast_eq_one_of_not_dvd hp (Nat.not_dvd_of_pos_of_lt (by decide) ho)
    exact (congrArg norm (map_ofNat (R.rootField i).val 2)).trans ht
  exact (N.mem_ramified_iff e s a b i).mpr ⟨h,
    exists_fixed_nonnorm (spectral_root hK i) h.reverses.involution h.involutive h2 hσ⟩

include hK hp ho in
theorem ramified_eq : ramifiedRootIndices (N.roots e s a b).factor = R.inertiaIndices := by
  ext i
  simp only [inertiaIndices, Finset.mem_filter, Finset.mem_univ, true_and]
  exact N.ramified_iff hK hp ho e s a b i

include hK hp ho in
theorem trivialOnUnits_iff (i : R.Index) :
    ((N.roots e s a b).factor i).trivialOnUnits ↔ ¬R.InertiaSymmetric i := by
  classical
  rw [← N.ramified_iff hK hp ho e s a b i]
  simp [ramifiedRootIndices]

end NormCharacters
end DiagramRootChart
end Langlands.Endoscopy.Weighted
