import Langlands.Endoscopy.EllipticSL2.AuxiliaryTopology
import Langlands.Endoscopy.EllipticSL2.TraceTests

/-! # Test functions on the elliptic root cover and the auxiliary torus -/

noncomputable section

open Langlands.HarmonicAnalysis

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  torus_isTopologicalGroup torus_t2 torus_compact
attribute [local instance high] torusTopology

variable {F : Type} [NontriviallyNormedField F] {d : F} {ρ : (Extension d)ˣ →* ℂˣ}

/-- Genuine Schwartz–Bruhat functions on the actual pullback. -/
def genuineTests (d : F) [Fact (¬ IsSquare d)] : Submodule ℂ (genuineSpace d) :=
  (schwartzBruhatSubmodule (rootCover d)).comap (genuineSpace d).subtype

/-- Locally constant functions transforming by the inverse of `lambdaOne ρ`.
Support modulo scalars is automatic for the elliptic quotient. -/
def auxiliaryTests (ρ : (Extension d)ˣ →* ℂˣ) : Submodule ℂ (auxiliarySpace ρ) where
  carrier := {g | IsLocallyConstant g.val}
  zero_mem' := IsLocallyConstant.const 0
  add_mem' hf hg := hf.comp₂ hg (· + ·)
  smul_mem' c _ hf := hf.comp (c • ·)

variable [ProperSpace F] [CharZero F] [Fact (¬ IsSquare d)]

theorem mem_auxiliaryTests_iff (g : auxiliarySpace ρ) :
    g ∈ auxiliaryTests ρ ↔ IsLocallyConstant g.val ∧
      ∃ C : Set (Extension d)ˣ, IsCompact C ∧ ∀ y, g.val y ≠ 0 →
        ∃ x ∈ C, ∃ u : Fˣ, x * scalarUnits d u = y := by
  obtain ⟨C, hC, h⟩ := exists_compact_scalarRepresentatives d
  exact ⟨fun hg => ⟨hg, C, hC, fun y _ => h y⟩, And.left⟩

theorem auxiliaryTests_projected_support (g : auxiliaryTests ρ) :
    IsCompact (hilbertMap d '' Function.support g.val.val) := by
  have hc : IsLocallyConstant g.val.val := g.property
  have h : IsClosed (Function.support g.val.val) := (hc {0}).isClosed_compl
  have he : hilbertMap d ⁻¹' (hilbertMap d '' Function.support g.val.val) =
      Function.support g.val.val := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
    rintro y ⟨x, hx, he⟩
    obtain ⟨u, hu⟩ := (hilbertMap_eq_one_iff (d := d) (y / x)).mp (by
      rw [map_div, he, div_self'])
    rw [← show x * scalarUnits d u = y by rw [hu, mul_div_cancel], Function.mem_support,
      (auxiliarySpace_iff ρ _).mp g.val.property]
    exact mul_ne_zero hx (ρ _).ne_zero
  exact ((hilbertMap_isQuotientMap d).isCoinducing.isClosed_preimage.mp (he.symm ▸ h)).isCompact

private theorem map_tests {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (e : V ≃ₗ[ℂ] W) (A : Submodule ℂ V) (B : Submodule ℂ W)
    (h : ∀ v, e v ∈ B ↔ v ∈ A) : A.map e.toLinearMap = B := by
  ext w
  obtain ⟨v,rfl⟩ := e.surjective w
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, h]

variable (hl : LocalClasses d)

/-- Restriction of the genuine lift to the two Schwartz–Bruhat spaces. -/
def genuineTestsEquiv : SchwartzBruhat (Torus d) ≃ₗ[ℂ] genuineTests d :=
  (genuineEquiv hl).ofSubmodules _ _ (map_tests _ _ _ (by
    intro f
    have := rootCover_compact hl
    change (IsLocallyConstant (genuineEquiv hl f).val ∧ HasCompactSupport _) ↔
      (IsLocallyConstant f ∧ HasCompactSupport f)
    rw [genuineEquiv_isLocallyConstant_iff]
    exact ⟨fun h => ⟨h.1, HasCompactSupport.of_compactSpace _⟩,
      fun h => ⟨h.1, HasCompactSupport.of_compactSpace _⟩⟩))

theorem genuineTestsEquiv_apply (g : SchwartzBruhat (Torus d)) (p : rootCover d) :
    (genuineTestsEquiv hl g).val.val p = g (rootProjection d p) * (liftSign hl p : ℂ) := rfl

variable (hρ : IsLocallyConstant ρ)

/-- Twisted pullback identifies ordinary tests with auxiliary tests. -/
def auxiliaryTestsEquiv (hρ : IsLocallyConstant ρ) :
    SchwartzBruhat (Torus d) ≃ₗ[ℂ] auxiliaryTests ρ :=
  (LinearEquiv.ofBijective _ (auxiliaryLift_bijective ρ)).ofSubmodules _ _ (map_tests _ _ _ (by
    intro f
    change IsLocallyConstant (auxiliaryLift ρ f).val ↔
      (IsLocallyConstant f ∧ HasCompactSupport f)
    rw [auxiliaryLift_isLocallyConstant_iff hρ]
    exact ⟨fun h => ⟨h, HasCompactSupport.of_compactSpace _⟩, And.left⟩))

theorem auxiliaryTestsEquiv_apply (g : SchwartzBruhat (Torus d)) (y : (Extension d)ˣ) :
    (auxiliaryTestsEquiv hρ g).val.val y = g (hilbertMap d y) * (ρ y : ℂ) := rfl

/-- The genuine to auxiliary comparison on test functions. -/
def testComparison (hρ : IsLocallyConstant ρ) (hl : LocalClasses d) :
    genuineTests d ≃ₗ[ℂ] auxiliaryTests ρ :=
  (auxiliaryComparison ρ hl).ofSubmodules _ _ (map_tests _ _ _ (by
    intro g
    have := rootCover_compact hl
    change IsLocallyConstant (auxiliaryComparison ρ hl g).val ↔
      (IsLocallyConstant g.val ∧ HasCompactSupport g.val)
    rw [auxiliaryComparison_isLocallyConstant_iff hl hρ]
    exact ⟨fun h => ⟨h, HasCompactSupport.of_compactSpace _⟩, And.left⟩))

theorem testComparison_apply (g : genuineTests d) (p : auxiliaryPullback d) :
    (testComparison hρ hl g).val.val p.val.1 = g.val.val p.val.2 * (auxiliaryMu ρ hl p : ℂ) :=
  auxiliaryComparison_apply ρ hl g.val p

theorem testComparison_genuineTestsEquiv (g : SchwartzBruhat (Torus d)) :
    testComparison hρ hl (genuineTestsEquiv hl g) = auxiliaryTestsEquiv hρ g :=
  Subtype.ext (auxiliaryComparison_lift hl g.val)

private theorem inv_mul_square (a : ℂ) (u : ℂˣ) :
    a * (↑(u⁻¹) : ℂ) * (u : ℂ) ^ 2 = a * (u : ℂ) := by
  rw [mul_assoc, sq, ← mul_assoc (↑(u⁻¹) : ℂ), ← Units.val_mul, inv_mul_cancel,
    Units.val_one, one_mul]

theorem genuineTestsEquiv_even_iff (g : SchwartzBruhat (Torus d)) :
    (∀ p, (genuineTestsEquiv hl g).val.val p⁻¹ = (genuineTestsEquiv hl g).val.val p) ↔
      g ∈ evenTests d := by
  have he (p : rootCover d) : (genuineTestsEquiv hl g).val.val p⁻¹ =
      g (rootProjection d p)⁻¹ * (liftSign hl p : ℂ) := by
    rw [genuineTestsEquiv_apply, map_inv, map_inv]
    simpa only [liftSign_sq, mul_one] using inv_mul_square (g (rootProjection d p)⁻¹) (liftSign hl p)
  constructor
  · intro h z
    have hz := h (rootSection d z)
    rw [he, genuineTestsEquiv_apply, rootProjection_section] at hz
    exact mul_right_cancel₀ (liftSign hl _).ne_zero hz
  · intro h p
    rw [he, genuineTestsEquiv_apply, h (rootProjection d p)]

theorem auxiliaryTestsEquiv_even_iff (g : SchwartzBruhat (Torus d)) :
    (∀ y, (auxiliaryTestsEquiv hρ g).val.val y⁻¹ * (ρ y : ℂ) ^ 2 =
      (auxiliaryTestsEquiv hρ g).val.val y) ↔ g ∈ evenTests d := by
  simp only [auxiliaryTestsEquiv_apply, map_inv, inv_mul_square]
  constructor
  · intro h z
    obtain ⟨y, rfl⟩ := hilbertMap_surjective z
    exact mul_right_cancel₀ (ρ y).ne_zero (h y)
  · intro h y
    rw [h (hilbertMap d y)]

set_option maxHeartbeats 500000 in
theorem testComparison_even_iff (g : genuineTests d) :
    (∀ y, (testComparison hρ hl g).val.val y⁻¹ * (ρ y : ℂ) ^ 2 =
      (testComparison hρ hl g).val.val y) ↔ ∀ p, g.val.val p⁻¹ = g.val.val p := by
  obtain ⟨f,rfl⟩ := (genuineTestsEquiv hl).surjective g
  rw [testComparison_genuineTestsEquiv]
  exact (auxiliaryTestsEquiv_even_iff hρ f).trans (genuineTestsEquiv_even_iff hl f).symm

end Langlands.Endoscopy.EllipticSL2
