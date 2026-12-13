import Langlands.AbelianScheme.LocalSemistableExtension
import Langlands.Galois.Local.ResidueProjectionIntegers
import Langlands.Galois.Local.ResidueProjectionInertia

/-! # Residue actions over a finite extension with spectral integers -/
noncomputable section

open ValuativeRel IsLocalRing Langlands.LocalGalois

namespace Langlands.AbelianScheme.HasSpectralIntegers

variable (K L Ω : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Field L] [Algebra K L] [FiniteDimensional K L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
  [Algebra L Ω] [IsScalarTower K L Ω] [IsSepClosure L Ω] (h : HasSpectralIntegers K L)

include h in
/-- The subrings of integers computed over `K` and `L` agree in the common closure. -/
theorem closureIntegers_eq : (extensionIntegers K Ω).toSubring =
    (SepClosed.closureIntegers L Ω).toSubring := by
  let : Algebra (extensionIntegers K L) Ω :=
    ((algebraMap L Ω).comp (extensionIntegers K L).subtype).toAlgebra
  have : IsScalarTower (baseIntegers K) (extensionIntegers K L) Ω :=
    IsScalarTower.of_algebraMap_eq fun x => IsScalarTower.algebraMap_apply K L Ω x.val
  ext x
  refine (integral_iff_mem_spectralIntegers K Ω x).symm.trans ?_
  refine Iff.trans ?_ (SepClosed.isIntegral_iff_mem_closureIntegers L Ω x)
  have he : IsIntegral (extensionIntegers K L) x ↔ IsIntegral 𝒪[L] x :=
    (RingEquiv.subringCongr h).isIntegral_iff (by ext y; rfl) x
  exact Iff.trans ⟨fun hx => hx.tower_top, fun hx => isIntegral_trans _ hx⟩ he

variable [IsAlgClosed Ω]

/-- The residue field for the spectral norm over `K` identified with the
algebraic closure of the residue field of `L`. -/
def residueComparison : ResidueField (extensionIntegers K Ω) ≃+* AlgebraicClosure 𝓀[L] :=
  (show ResidueField (extensionIntegers K Ω) ≃+* ResidueField (SepClosed.closureIntegers L Ω) from
    ResidueField.mapEquiv (RingEquiv.subringCongr (h.closureIntegers_eq K L Ω))).trans
    (SepClosed.residueClosureEquiv L Ω)

/-- Restriction of scalars on the Galois side corresponds to this residue identification. -/
theorem residueComparison_apply (σ : Gal(Ω/L)) (x : ResidueField (extensionIntegers K Ω)) :
    h.residueComparison K L Ω (residueHom K Ω (σ.restrictScalars K) x) =
      (SepClosed.absoluteResidueHom L Ω σ).toRingHom (h.residueComparison K L Ω x) := by
  let e := SepClosed.residueClosureEquiv L Ω
  let f : ResidueField (extensionIntegers K Ω) ≃+* ResidueField (SepClosed.closureIntegers L Ω) :=
    ResidueField.mapEquiv (RingEquiv.subringCongr (h.closureIntegers_eq K L Ω))
  let := localNormedField L
  let := localNormedField_ultrametric L
  let := localNormedField_complete L
  change e (f _) = e (residueHom L Ω σ (e.symm (e (f x))))
  rw [e.symm_apply_apply]
  obtain ⟨a, rfl⟩ := residue_surjective x
  rfl

include h in
/-- Testing for a fixed power on the residue closure is independent of the two presentations. -/
theorem residuePower_iff (σ : Gal(Ω/L)) (q : ℕ) :
    (∀ x, residueHom K Ω (σ.restrictScalars K) x = x ^ q) ↔
    (∀ y, (SepClosed.absoluteResidueHom L Ω σ).toRingHom y = y ^ q) := by
  constructor
  · intro hx y
    obtain ⟨x, rfl⟩ := (h.residueComparison K L Ω).surjective y
    rw [← residueComparison_apply K L Ω h, hx, map_pow]
  · intro hy x
    apply (h.residueComparison K L Ω).injective
    rw [residueComparison_apply K L Ω h, hy, map_pow]

include h in
/-- Inertia over the extension acts trivially on the original residue closure. -/
theorem restrict_inertia (τ : SepClosed.absoluteInertia L Ω) :
    residueHom K Ω (τ.val.restrictScalars K) = 1 := by
  have he : SepClosed.absoluteResidueHom L Ω τ.val = 1 := by
    rw [← MonoidHom.mem_ker, SepClosed.absoluteResidueHom_ker]
    exact τ.property
  ext x
  apply (h.residueComparison K L Ω).injective
  rw [residueComparison_apply K L Ω h, he]
  rfl

end Langlands.AbelianScheme.HasSpectralIntegers
