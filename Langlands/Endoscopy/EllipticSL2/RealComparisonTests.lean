import Langlands.Endoscopy.EllipticSL2.RealHilbert
import Langlands.Endoscopy.EllipticSL2.AuxiliaryTopology
import Langlands.Endoscopy.EllipticSL2.RealImage

/-! # Smooth tests on the real elliptic double cover and scalar extension -/

noncomputable section

namespace Langlands.Endoscopy.EllipticSL2

open RealSheets

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  torus_isTopologicalGroup torus_t2 torus_compact
attribute [local instance high] torusTopology

variable {d : ℝ} [Fact (¬ IsSquare d)] {ρ : (Extension d)ˣ →* ℂˣ}

/-- On each sheet of the real double cover, require smoothness in the ellipse coordinates. -/
def realGenuineTests (d : ℝ) [Fact (¬ IsSquare d)] : Submodule ℂ (genuineSpace d) where
  carrier := {f | ∀ a : ℤˣ, (fun z => f.val ((rootSplit (localStatement.2.1 d).1).symm (z,a))) ∈
    torusTests d}
  zero_mem' _ := (torusTests d).zero_mem
  add_mem' hf hg a := (torusTests d).add_mem (hf a) (hg a)
  smul_mem' c _ hf a := (torusTests d).smul_mem c (hf a)

/-- Smooth functions on the scalar extension transforming by the inverse of `lambdaOne ρ`. -/
def realAuxiliaryTests (ρ : (Extension d)ˣ →* ℂˣ) : Submodule ℂ (auxiliarySpace ρ) :=
  (smoothUnits d).comap (auxiliarySpace ρ).subtype

theorem mem_realAuxiliaryTests_iff (g : auxiliarySpace ρ) :
    g ∈ realAuxiliaryTests ρ ↔ g.val ∈ smoothUnits d ∧
      ∃ C : Set (Extension d)ˣ, IsCompact C ∧ ∀ y, g.val y ≠ 0 →
        ∃ x ∈ C, ∃ u : ℝˣ, x * scalarUnits d u = y := by
  obtain ⟨C, hC, h⟩ := exists_compact_scalarRepresentatives d
  exact ⟨fun hg => ⟨hg, C, hC, fun y _ => h y⟩, And.left⟩

theorem genuineEquiv_sheet (hl : LocalClasses d) (g : Torus d → ℂ) (a : ℤˣ) :
    (fun z => (genuineEquiv hl g).val ((rootSplit hl).symm (z,a))) = ((a : ℤ) : ℂ) • g := by
  funext z
  rw [genuineEquiv_apply, ← rootSplit_fst hl]
  change g _ * (((rootSplit hl ((rootSplit hl).symm (z,a))).2 : ℤ) : ℂ) = ((a : ℤ) : ℂ) * g z
  rw [MulEquiv.apply_symm_apply, mul_comm]

theorem genuineEquiv_mem_realGenuineTests_iff (hl : LocalClasses d) (g : Torus d → ℂ) :
    genuineEquiv hl g ∈ realGenuineTests d ↔ g ∈ torusTests d := by
  change (∀ a : ℤˣ, (fun z => (genuineEquiv hl g).val ((rootSplit hl).symm (z,a))) ∈
    torusTests d) ↔ _
  simp only [genuineEquiv_sheet]
  exact ⟨fun h => by simpa using h 1, fun h a => (torusTests d).smul_mem _ h⟩

variable (hρ : (fun y => (ρ y : ℂ)) ∈ smoothUnits d)

include hρ in
theorem auxiliaryLift_mem_realAuxiliaryTests_iff (g : Torus d → ℂ) :
    auxiliaryLift ρ g ∈ realAuxiliaryTests ρ ↔ g ∈ torusTests d := by
  rw [← smoothUnits_hilbertMap_iff]
  obtain ⟨R,hR,hr⟩ := hρ
  constructor
  · rintro ⟨H,hH,h⟩
    have hn : ∀ p ∈ unitDomain d, R p ≠ 0 := by
      intro p hp
      obtain ⟨y,rfl⟩ := (unitDomain_iff p).mp hp
      rw [← hr y]
      exact (ρ y).ne_zero
    rw [← auxiliaryLift_untwist (ρ := ρ)]
    refine ⟨H * R⁻¹,hH.mul (hR.inv hn),fun y => ?_⟩
    change (auxiliaryLift ρ g).val y / (ρ y : ℂ) = _
    rw [div_eq_mul_inv]
    exact congrArg₂ (· * ·) (h y) (congrArg Inv.inv (hr y))
  · rintro ⟨H,hH,h⟩
    refine ⟨H * R, hH.mul hR, fun y => ?_⟩
    exact congrArg₂ (· * ·) (h y) (hr y)

private theorem map_real_tests {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (e : V ≃ₗ[ℂ] W) (A : Submodule ℂ V) (B : Submodule ℂ W)
    (h : ∀ v, e v ∈ B ↔ v ∈ A) : A.map e.toLinearMap = B := by
  ext w
  obtain ⟨v,rfl⟩ := e.surjective w
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, h]

/-- Smooth lift to the genuine space on the real elliptic cover. -/
def realGenuineTestsEquiv (d : ℝ) [Fact (¬ IsSquare d)] :
    torusTests d ≃ₗ[ℂ] realGenuineTests d :=
  (genuineEquiv (localStatement.2.1 d).1).ofSubmodules _ _
    (map_real_tests _ _ _ (genuineEquiv_mem_realGenuineTests_iff _))

/-- Smooth twisted Hilbert pullback. -/
def realAuxiliaryTestsEquiv (hρ : (fun y => (ρ y : ℂ)) ∈ smoothUnits d) :
    torusTests d ≃ₗ[ℂ] realAuxiliaryTests ρ :=
  (LinearEquiv.ofBijective _ (auxiliaryLift_bijective ρ)).ofSubmodules _ _
    (map_real_tests _ _ _ (auxiliaryLift_mem_realAuxiliaryTests_iff hρ))

/-- Change from the genuine to the scalar extension realization of real tests. -/
def realTestComparison (hρ : (fun y => (ρ y : ℂ)) ∈ smoothUnits d) :
    realGenuineTests d ≃ₗ[ℂ] realAuxiliaryTests ρ :=
  (realGenuineTestsEquiv d).symm.trans (realAuxiliaryTestsEquiv hρ)

theorem realGenuineTestsEquiv_apply (g : torusTests d) (p : rootCover d) :
    (realGenuineTestsEquiv d g).val.val p =
      g.val (rootProjection d p) * (liftSign (localStatement.2.1 d).1 p : ℂ) := rfl

theorem realAuxiliaryTestsEquiv_apply (g : torusTests d) (y : (Extension d)ˣ) :
    (realAuxiliaryTestsEquiv hρ g).val.val y = g.val (hilbertMap d y) * (ρ y : ℂ) := rfl

theorem realTestComparison_apply (g : realGenuineTests d) (p : auxiliaryPullback d) :
    (realTestComparison hρ g).val.val p.val.1 = g.val.val p.val.2 *
      (auxiliaryMu ρ (localStatement.2.1 d).1 p : ℂ) :=
  auxiliaryComparison_apply ρ (localStatement.2.1 d).1 g.val p

theorem realTestComparison_genuine (g : torusTests d) :
    realTestComparison hρ (realGenuineTestsEquiv d g) = realAuxiliaryTestsEquiv hρ g := by
  simp [realTestComparison]

private theorem twist_inverse (a : ℂ) (u : ℂˣ) :
    a * (↑(u⁻¹) : ℂ) * (u : ℂ) ^ 2 = a * (u : ℂ) := by
  rw [mul_assoc, sq, ← mul_assoc (↑(u⁻¹) : ℂ), ← Units.val_mul, inv_mul_cancel,
    Units.val_one, one_mul]

theorem realGenuineTestsEquiv_even_iff (g : torusTests d) :
    (∀ p, (realGenuineTestsEquiv d g).val.val p⁻¹ = (realGenuineTestsEquiv d g).val.val p) ↔
      g ∈ realEvenTests d := by
  have he (p : rootCover d) : (realGenuineTestsEquiv d g).val.val p⁻¹ =
      g.val (rootProjection d p)⁻¹ * (liftSign (localStatement.2.1 d).1 p : ℂ) := by
    rw [realGenuineTestsEquiv_apply, map_inv, map_inv]
    simpa only [liftSign_sq, mul_one] using
      twist_inverse (g.val (rootProjection d p)⁻¹) (liftSign (localStatement.2.1 d).1 p)
  constructor
  · intro h z
    have hz := h (rootSection d z)
    rw [he, realGenuineTestsEquiv_apply, rootProjection_section] at hz
    exact mul_right_cancel₀ (Units.ne_zero _) hz
  · intro h p
    rw [he, realGenuineTestsEquiv_apply, h (rootProjection d p)]

theorem realAuxiliaryTestsEquiv_even_iff (g : torusTests d) :
    (∀ y, (realAuxiliaryTestsEquiv hρ g).val.val y⁻¹ * (ρ y : ℂ) ^ 2 =
      (realAuxiliaryTestsEquiv hρ g).val.val y) ↔ g ∈ realEvenTests d := by
  simp only [realAuxiliaryTestsEquiv_apply, map_inv, twist_inverse]
  constructor
  · intro h z
    obtain ⟨y, rfl⟩ := hilbertMap_surjective z
    exact mul_right_cancel₀ (ρ y).ne_zero (h y)
  · intro h y
    rw [h (hilbertMap d y)]

set_option maxHeartbeats 500000 in
theorem realTestComparison_even_iff (g : realGenuineTests d) :
    (∀ y, (realTestComparison hρ g).val.val y⁻¹ * (ρ y : ℂ) ^ 2 =
      (realTestComparison hρ g).val.val y) ↔ ∀ p, g.val.val p⁻¹ = g.val.val p := by
  obtain ⟨f,rfl⟩ := (realGenuineTestsEquiv d).surjective g
  simp only [realTestComparison_genuine]
  exact (realAuxiliaryTestsEquiv_even_iff hρ f).trans (realGenuineTestsEquiv_even_iff f).symm

end Langlands.Endoscopy.EllipticSL2
