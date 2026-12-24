import Langlands.Endoscopy.EllipticSL2.RealCharacter
import Langlands.Endoscopy.EllipticSL2.RealComparison
import Langlands.Endoscopy.EllipticSL2.RealInversion

/-! # Simultaneous real transfer for the elliptic root cover and all auxiliary characters -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory

namespace Langlands.Endoscopy.EllipticSL2

open RealSheets

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  torus_isTopologicalGroup torus_t2 torus_compact sl2_locallyCompact
attribute [local instance high] torusTopology

variable {d : ℝ} [Fact (¬ IsSquare d)]

/-- The family of all smooth auxiliary tests associated to a genuine test. -/
def realAuxiliaryFamily (d : ℝ) [Fact (¬ IsSquare d)] : realGenuineTests d →ₗ[ℂ]
    (∀ ρ : (Extension d)ˣ →ₜ* ℂˣ, realAuxiliaryTests ρ.toMonoidHom) :=
  LinearMap.pi fun ρ =>
    (realTestComparison (ρ := ρ.toMonoidHom) (auxiliaryCharacter_smooth ρ)).toLinearMap

variable (G : realGenuineTests d)
  (A : ∀ ρ : (Extension d)ˣ →ₜ* ℂˣ, realAuxiliaryTests ρ.toMonoidHom)

theorem realAuxiliaryFamily_apply (ρ : (Extension d)ˣ →ₜ* ℂˣ) (x : auxiliaryPullback d) :
    (realAuxiliaryFamily d G ρ).val.val x.val.1 = G.val.val x.val.2 *
      (auxiliaryMu ρ.toMonoidHom (localStatement.2.1 d).1 x : ℂ) :=
  realTestComparison_apply (ρ := ρ.toMonoidHom) (auxiliaryCharacter_smooth ρ) G x

theorem eq_realAuxiliaryFamily_iff :
    A = realAuxiliaryFamily d G ↔ ∀ ρ (x : auxiliaryPullback d),
      (A ρ).val.val x.val.1 = G.val.val x.val.2 *
        (auxiliaryMu ρ.toMonoidHom (localStatement.2.1 d).1 x : ℂ) := by
  constructor
  · rintro rfl
    exact realAuxiliaryFamily_apply G
  · intro h
    funext ρ
    apply Subtype.ext
    apply Subtype.ext
    funext y
    exact (h ρ (auxiliarySection d y)).trans (realAuxiliaryFamily_apply G ρ
      (auxiliarySection d y)).symm

variable [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [MeasurableSpace (Torus d)] [BorelSpace (Torus d)]
  (a : ℝˣ) (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure] (dt : Measure (Torus d)) [dt.IsHaarMeasure]
  (t : ℝˣ) (f f₀ : groupTests)

theorem realComparison_eq_iff :
    (realGenuineTransfer a μ dt t f = G ∧
      ∀ ρ : (Extension d)ˣ →ₜ* ℂˣ, realAuxiliaryTransfer a μ dt t (ρ := ρ.toMonoidHom)
        (auxiliaryCharacter_smooth ρ) f = A ρ) ↔
    AllRealTransfers a μ dt t f ((realGenuineTestsEquiv d).symm G) ∧
      A = realAuxiliaryFamily d G := by
  have h : AllRealTransfers a μ dt t f ((realGenuineTestsEquiv d).symm G) ↔
      realGenuineTransfer a μ dt t f = G := by
    rw [allRealTransfers_iff, realGenuineTransfer_eq_iff, eq_comm]
  refine Iff.trans ?_ (and_congr h.symm Iff.rfl)
  refine and_congr_right fun he => ?_
  have hc (ρ : (Extension d)ˣ →ₜ* ℂˣ) : realAuxiliaryFamily d G ρ =
      realAuxiliaryTransfer a μ dt t (ρ := ρ.toMonoidHom) (auxiliaryCharacter_smooth ρ) f := by
    rw [← he]
    exact realTransfer_comparison a μ dt t (ρ := ρ.toMonoidHom) (auxiliaryCharacter_smooth ρ) f
  constructor
  · intro ha
    funext ρ
    exact (ha ρ).symm.trans (hc ρ).symm
  · rintro rfl ρ
    exact (hc ρ).symm

theorem realComparison_orbits_iff (hf : SameRealRegularIntegrals μ f f₀) :
    (realGenuineTransfer a μ dt t f = G ∧
      ∀ ρ : (Extension d)ˣ →ₜ* ℂˣ, realAuxiliaryTransfer a μ dt t (ρ := ρ.toMonoidHom)
        (auxiliaryCharacter_smooth ρ) f = A ρ) ↔
    PrescribesRealOrbits a μ dt t f f₀ ((realGenuineTestsEquiv d).symm G) ∧
      A = realAuxiliaryFamily d G := by
  rw [prescribesRealOrbits_iff a μ dt t f f₀ _ hf, realComparison_eq_iff]

/-- Simultaneous smooth transfer with all regular stable integrals fixed. -/
theorem exists_realComparison_fixed_regular_iff :
    (∃ x, SameRealRegularIntegrals μ x f₀ ∧ realGenuineTransfer a μ dt t x = G ∧
      ∀ ρ : (Extension d)ˣ →ₜ* ℂˣ, realAuxiliaryTransfer a μ dt t (ρ := ρ.toMonoidHom)
        (auxiliaryCharacter_smooth ρ) x = A ρ) ↔
    (∀ p, G.val.val p⁻¹ = G.val.val p) ∧ ∀ ρ (q : auxiliaryPullback d),
      (A ρ).val.val q.val.1 = G.val.val q.val.2 *
        (auxiliaryMu ρ.toMonoidHom (localStatement.2.1 d).1 q : ℂ) := by
  have h : (∃ x, SameRealRegularIntegrals μ x f₀ ∧
      PrescribesRealOrbits a μ dt t x f₀ ((realGenuineTestsEquiv d).symm G)) ↔
      (realGenuineTestsEquiv d).symm G ∈ realEvenTests d :=
    exists_prescribesRealOrbits_iff a μ dt t f₀ _
  refine Iff.trans ?_ (and_congr (h.trans (realGenuineTestsEquiv_symm_even_iff G))
    (eq_realAuxiliaryFamily_iff G A))
  constructor
  · rintro ⟨x,hx,hxa⟩
    obtain ⟨hp,he⟩ := (realComparison_orbits_iff G A a μ dt t x f₀ hx).mp hxa
    exact ⟨⟨x,hx,hp⟩,he⟩
  · rintro ⟨⟨x,hx,hp⟩,he⟩
    exact ⟨x,hx,(realComparison_orbits_iff G A a μ dt t x f₀ hx).mpr ⟨hp,he⟩⟩

end Langlands.Endoscopy.EllipticSL2
