import Langlands.Representation.RealReductive.ComplexGroupGKModule
import Langlands.Representation.RealReductive.ComplexGroupHarishChandraComparisonProof
import Langlands.Representation.RealReductive.ComplexGeneralLinearCoordinatesProof
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.AdmissibleFiniteVectorsSmoothProof

/-!
# Irreducibility and admissibility of the `(𝔤𝔩_n(ℂ), U(n))`-module of a unitary representation

For a unitary irreducible representation `P : ComplexGroupRepresentation n`, the
`(𝔤𝔩_n(ℂ), U(n))`-module `(kRep P, gkLie P)` of its `U(n)`-finite vectors is irreducible
(`isIrreducible`) and admissible (`isAdmissible`).
-/

noncomputable section

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open scoped TensorProduct Matrix

set_option autoImplicit false

namespace Langlands.RealReductive.ComplexGroupGK

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} (P : ComplexGroupRepresentation n)

/-- `P` as a Hilbert representation. -/
def hilbert : HilbertRepresentation.{0, 0} (ComplexGroup n) :=
  { Space := P.Space, action := P.action, continuous_action := P.continuous_action }

/-- The Harish-Chandra comparison for `P`, with `U = id`. -/
theorem comparison :
    (complexMatrixGroup n).maximalCompact = (compactInvolution n).unitary ∧
    IsAdmissibleLC (hilbert P).action (complexMatrixGroup n).maximalCompact ∧
    IsIrreducibleGKModule
      (harishChandraKAction (complexMatrixGroup n) (hilbert P).toFrechet)
      (harishChandraLieAction (complexMatrixGroup n) (hilbert P).toFrechet) ∧
    ∃ (E : harishChandraSpace (complexMatrixGroup n) (hilbert P).toFrechet ≃ₗ[ℂ]
        (complexFinite n P.action).toSubmodule)
      (eP : (complexMatrixGroup n).complexLieAlgebra ≃ₗ⁅ℂ⁆ HarrisUnitaryLieAlgebra n Bool),
      (∀ x, (E x : P.Space) = (x : (hilbert P).toFrechet.Space)) ∧
      (∀ (z : ℂ) (X : (complexMatrixGroup n).lieAlgebra),
        eP (z ⊗ₜ[ℝ] X) = z • complexification (X : MatrixAlgebra n)) ∧
      (∀ k x, (E (harishChandraKAction (complexMatrixGroup n) (hilbert P).toFrechet k x) :
        P.Space) = P.action (k : ComplexGroup n) (E x : P.Space)) ∧
      (∀ Z x, E (harishChandraLieAction (complexMatrixGroup n) (hilbert P).toFrechet Z x) =
        P.lie (eP Z) (E x)) := by
  obtain ⟨eK, eL, eP, -, -, heP, hcurve, -⟩ := complexGeneralLinearCoordinates n
    (complexMatrixGroup n) complexMatrixGroup_toUnits complexMatrixGroup_dagger
  have hHC := isHarishChandraModuleOf_harishChandra (complexMatrixGroup n) (hilbert P).toFrechet
  obtain ⟨hK, hadm, hirr, E, hE, hEK, hEL⟩ := complexGroupHarishChandraComparison n
    (complexMatrixGroup n) complexMatrixGroup_toUnits complexMatrixGroup_dagger eP heP hcurve P
    (hilbert P) (ContinuousLinearEquiv.refl ℂ P.Space) (fun _ _ => rfl) _ _ hHC
  exact ⟨hK, hadm, (isTopologicallyIrreducibleLC_iff_isIrreducibleGKModule hadm hHC).mp hirr,
    E, eP, hE, heP, hEK, hEL⟩

/-- A point of the maximal compact subgroup comes from a unitary matrix. -/
theorem exists_unitaryUnit_eq
    (hK : (complexMatrixGroup n).maximalCompact = (compactInvolution n).unitary)
    (k : (complexMatrixGroup n).maximalCompact) :
    ∃ k' : Matrix.unitaryGroup (Fin n) ℂ, unitaryUnit k' = (k : ComplexGroup n) := by
  have hk : (k : ComplexGroup n) ∈ (compactInvolution n).unitary := hK ▸ k.2
  obtain ⟨k', hk'⟩ := toCompact_surjective ⟨_, hk⟩
  exact ⟨k', congrArg Subtype.val hk'⟩

/-- **Irreducibility.** -/
theorem isIrreducible : IsIrreducibleGKModule (kRep P) (gkLie P) := by
  obtain ⟨hK, -, hGK, E, eP, -, -, hEK, hEL⟩ := comparison P
  refine ⟨?_, fun W hWK hWL => ?_⟩
  · obtain ⟨x, y, hxy⟩ := hGK.1
    exact ⟨E x, E y, fun h => hxy (E.injective h)⟩
  let W' := W.comap E.toLinearMap
  have hK' : ∀ k, ∀ x ∈ W',
      harishChandraKAction (complexMatrixGroup n) (hilbert P).toFrechet k x ∈ W' := by
    intro k x hx
    obtain ⟨k', hk'⟩ := exists_unitaryUnit_eq hK k
    have h : E (harishChandraKAction (complexMatrixGroup n) (hilbert P).toFrechet k x) =
        kRep P k' (E x) := Subtype.ext ((hEK k x).trans (by rw [kRep_apply_coe, hk']))
    change E _ ∈ W
    rw [h]
    exact hWK k' _ hx
  have hL' : ∀ Z, ∀ x ∈ W',
      harishChandraLieAction (complexMatrixGroup n) (hilbert P).toFrechet Z x ∈ W' := by
    intro Z x hx
    change E _ ∈ W
    rw [hEL]
    have h : P.lie (eP Z) = gkLie P ((lieEquiv n).symm (eP Z)) := by
      change P.lie (eP Z) = P.lie (lieEquiv n ((lieEquiv n).symm (eP Z)))
      rw [LieEquiv.apply_symm_apply]
    rw [h]
    exact hWL _ _ hx
  rcases hGK.2 W' hK' hL' with h | h
  · left
    rw [eq_bot_iff]
    intro w hw
    have hw' : E.symm w ∈ W' := by
      change E (E.symm w) ∈ W
      rwa [LinearEquiv.apply_symm_apply]
    rw [h, Submodule.mem_bot] at hw'
    rw [Submodule.mem_bot, ← E.apply_symm_apply w, hw', map_zero]
  · right
    rw [eq_top_iff]
    intro w _
    have hw' : E.symm w ∈ W' := by rw [h]; trivial
    have := hw'
    change E (E.symm w) ∈ W at this
    rwa [LinearEquiv.apply_symm_apply] at this

/-- **Admissibility.** -/
theorem isAdmissible : IsAdmissibleGKModule (kRep P) := by
  obtain ⟨hK, hadm, -⟩ := comparison P
  intro d τ hτ
  let R := complexMatrixGroup n
  have hmem : ∀ k : R.maximalCompact,
      matrixOf (k : ComplexGroup n) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    intro k
    obtain ⟨k', hk'⟩ := exists_unitaryUnit_eq hK k
    rw [← hk', matrixOf_unitaryUnit]
    exact k'.2
  let φ : R.maximalCompact →* Matrix.unitaryGroup (Fin n) ℂ :=
    { toFun := fun k => ⟨matrixOf (k : ComplexGroup n), hmem k⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hφ : Continuous φ := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_apply ()).comp (Units.continuous_val.comp continuous_subtype_val)
  have hφu : ∀ k : R.maximalCompact, unitaryUnit (φ k) = (k : ComplexGroup n) :=
    fun k => Units.ext (funext fun _ => rfl)
  let ρ₀ := (hilbert P).toFrechet.linearRepresentation.comp R.maximalCompact.subtype
  let Q := gkIntertwiners ρ₀ d (τ.comp φ)
  have : FiniteDimensional ℂ Q := hadm d (τ.comp φ) (hτ.comp hφ)
  let F := (complexFinite n P.action).toSubmodule
  let Pt := gkIntertwiners (kRep P) d τ
  let j : Pt →ₗ[ℂ] Q :=
    LinearMap.codRestrict Q ((LinearMap.llcomp ℂ _ _ _ F.subtype).comp Pt.subtype) fun f => by
      intro k x
      change (f.val (τ (φ k) *ᵥ x) : P.Space) = P.action (k : ComplexGroup n) (f.val x)
      rw [f.prop (φ k) x, kRep_apply_coe, hφu]
  refine FiniteDimensional.of_injective j fun f g h => ?_
  exact Subtype.ext (LinearMap.ext fun x =>
    Subtype.val_injective (congrArg (fun q : Q => q.val x) h))

end Langlands.RealReductive.ComplexGroupGK
