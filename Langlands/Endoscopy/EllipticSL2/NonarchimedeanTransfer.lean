import Langlands.Endoscopy.EllipticSL2.SmoothTransfer
import Langlands.Endoscopy.EllipticSL2.LocalProof
import Langlands.Galois.Local.AbsoluteDefinitions
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalMinimalModulusDeterminant
import Langlands.Representation.Plancherel.FieldUnitsTopologyProof
import Mathlib.Analysis.Normed.Field.ProperSpace

/-! # Elliptic SL₂ transfer with the residue-normalized absolute value -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalField

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance] LocalGalois.localNormedField
attribute [local instance high] torusTopology
attribute [local instance] torus_isTopologicalGroup

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (d : F) [Fact (¬ IsSquare d)]

private theorem properLocal (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : ProperSpace K :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K

attribute [local instance] properLocal

variable [MeasurableSpace (SL(2, F))] [BorelSpace (SL(2, F))] [MeasurableSpace (Torus d)]
  (μ : Measure (SL(2, F))) [μ.IsHaarMeasure] (dt : Measure (Torus d)) (L : ℂ) (t : Fˣ)

/-- Transfer for a quadratic field over a nonarchimedean local field of characteristic zero,
using the residue-normalized absolute value and a chosen scalar for the λ-factor. -/
def nonarchimedeanTransfer : SchwartzBruhat (SL(2, F)) →ₗ[ℂ] SchwartzBruhat (Torus d) :=
  smoothTransfer μ dt L t (Plancherel.continuous_residueNormalizedAbsoluteValue F)
    (residueNormalizedAbsoluteValue_add_le_max F)
    (HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue F)
    (localStatement.1 F d).1 (exists_nonNorm (localStatement.1 F d).1).choose_spec

variable {d} {u : Fˣ} (hu : u ∉ normSubgroup d) {m : RegularMeasures d u}
  (f : SchwartzBruhat (SL(2, F)))

theorem nonarchimedeanTransfer_inv (z : Torus d) :
    nonarchimedeanTransfer d μ dt L t f z⁻¹ = nonarchimedeanTransfer d μ dt L t f z :=
  smoothTransfer_inv μ dt L t (Plancherel.continuous_residueNormalizedAbsoluteValue F)
    (residueNormalizedAbsoluteValue_add_le_max F)
    (HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue F)
    (localStatement.1 F d).1 (exists_nonNorm (localStatement.1 F d).1).choose_spec f z

include hu in
theorem nonarchimedeanTransfer_apply {z : Torus d} (hz : z.val.val.im ≠ 0) :
    nonarchimedeanTransfer d μ dt L t f z =
      regularTransfer μ dt f (residueNormalizedAbsoluteValue F) L t u z := by
  unfold nonarchimedeanTransfer
  let hl := (localStatement.1 F d).1
  exact (smoothTransfer_apply μ dt L t (Plancherel.continuous_residueNormalizedAbsoluteValue F)
    (residueNormalizedAbsoluteValue_add_le_max F)
    (HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue F)
    hl (exists_nonNorm hl).choose_spec f hz).trans
    (regularTransfer_congr μ dt f _ L t hl (exists_nonNorm hl).choose_spec hu (Or.inl rfl))

include hu in
theorem nonarchimedeanTransfer_hilbert (hd : d ≠ 0) {z : Torus d} (hz : z.val.val.im ≠ 0) :
    let κ := fun a : Fˣ => ((LocalClassField.hilbertSymbol F (Units.mk0 d hd) a : ℤ) : ℂ)
    nonarchimedeanTransfer d μ dt L t f z =
      κ t * (L * κ (Units.mk0 z.val.val.im hz) *
        (Real.sqrt (residueNormalizedAbsoluteValue F (torusDiscriminant z)) : ℂ) *
        (groupOrbit μ f (embed d z) / (dt.real Set.univ : ℂ) -
          groupOrbit μ f (scaled z u) / (dt.real Set.univ : ℂ))) := by
  have hk := (localStatement.1 F d).2 hd
  rw [nonarchimedeanTransfer_apply μ dt L t hu f hz,
    regularTransfer_expand μ dt L t (localStatement.1 F d).1 hu hz, normWeight_unit, hk,
    normWeight, dite_eq_left hz, hk]
  rfl

include hu in
theorem transfers_iff_eq_nonarchimedeanTransfer (h : ∀ z hz, CompatibleOrbits μ dt (m z hz))
    (g : SchwartzBruhat (Torus d)) :
    Transfers f (residueNormalizedAbsoluteValue F) L t m g ↔
      g = nonarchimedeanTransfer d μ dt L t f := by
  rw [transfers_iff_regularTransfer _ L t (localStatement.1 F d).1 hu hu h f.continuous
    f.hasCompactSupport]
  constructor
  · intro hg
    apply Subtype.ext
    exact eq_of_eqOn_regular g.continuous (nonarchimedeanTransfer d μ dt L t f).continuous
      fun w hw => (hg w hw).trans (nonarchimedeanTransfer_apply μ dt L t hu f hw).symm
  · rintro rfl w hw
    exact nonarchimedeanTransfer_apply μ dt L t hu f hw

include hu in
theorem transfersRoot_nonarchimedeanTransfer (h : ∀ z hz, CompatibleOrbits μ dt (m z hz))
    (hL : L ^ 2 = normWeight d (-1)) :
    TransfersRoot f (residueNormalizedAbsoluteValue F) L t m
      (genuineEquiv (localStatement.1 F d).1 (nonarchimedeanTransfer d μ dt L t f)) :=
  (transfersRoot_iff _ _ _ _ (localStatement.1 F d).1 m hL _).mpr
    ((transfers_iff_eq_nonarchimedeanTransfer μ dt L t hu f h _).mpr rfl)

include hu in
theorem transfersAuxiliary_nonarchimedeanTransfer (h : ∀ z hz, CompatibleOrbits μ dt (m z hz))
    (hL : L ^ 2 = normWeight d (-1)) (ρ χ : (Extension d)ˣ →* ℂˣ) (θ : Torus d →* ℂˣ) (s : Fˣ)
    (hχ : IsChi d χ) (hθ : ∀ x, rootParameter χ x * θ (hilbertMap d x) = 1) :
    let hl := (localStatement.1 F d).1
    TransfersAuxiliary f (residueNormalizedAbsoluteValue F) L t ρ χ θ s m
      (auxiliaryComparison ρ hl (genuineEquiv hl (nonarchimedeanTransfer d μ dt L t f))) :=
  (transfersAuxiliary_iff _ _ _ _ ρ χ θ s (localStatement.1 F d).1 m hχ hθ _).mpr
    (transfersRoot_nonarchimedeanTransfer μ dt L t hu f h hL)

theorem exists_nonarchimedeanTransfer [BorelSpace (Torus d)] [dt.IsHaarMeasure] :
    ∃ u : Fˣ, u ∉ normSubgroup d ∧ ∃ m : RegularMeasures d u,
      (∀ z hz, CompatibleOrbits μ dt (m z hz)) ∧
      ∀ f : SchwartzBruhat (SL(2, F)), ∀ g : SchwartzBruhat (Torus d),
        Transfers f (residueNormalizedAbsoluteValue F) L t m g ↔
          g = nonarchimedeanTransfer d μ dt L t f := by
  obtain ⟨u, hu⟩ := exists_nonNorm (localStatement.1 F d).1
  obtain ⟨m, h⟩ := exists_regularMeasures u μ dt
  exact ⟨u,hu,m,h,fun g => transfers_iff_eq_nonarchimedeanTransfer μ dt L t hu g h⟩

end Langlands.Endoscopy.EllipticSL2
