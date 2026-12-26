import Langlands.HarmonicAnalysis.UnitConjugation.SelfDualPi
import Langlands.HarmonicAnalysis.UnitConjugation.SelfDualPairingTransport
import Langlands.HarmonicAnalysis.FiniteDimensionalQuotient
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! # Self-dual measures of an orthogonal direct sum

For a symmetric nondegenerate form on a finite-dimensional space over a nonarchimedean local
field and complementary orthogonal subspaces `p` and `q`, the restricted forms are nondegenerate
and the self-dual measure is the image of the product of the self-dual measures of `p` and `q`
under addition. -/

namespace Langlands.Endoscopy.LieKernel.WeylSplit

open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/-- A subspace with an orthogonal complement meets its orthogonal only in `0`. -/
theorem disjoint_orthogonal {B : LinearMap.BilinForm F V} (hs : B.IsSymm)
    (hnd : B.Nondegenerate) {p q : Submodule F V} (hpq : IsCompl p q)
    (horth : ∀ v ∈ p, ∀ w ∈ q, B v w = 0) : Disjoint p (LinearMap.BilinForm.orthogonal B p) := by
  rw [Submodule.disjoint_def]
  intro v hv hvo
  apply hnd.2 v
  intro u
  have hu : u ∈ p ⊔ q := by rw [hpq.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hu
  have h1 : B a v = 0 := hvo a ha
  have h2 : B b v = 0 := by rw [hs.eq b v]; exact horth v hv b hb
  rw [map_add, LinearMap.add_apply, h1, h2, add_zero]

/-- The restriction of the form to a subspace with an orthogonal complement is
nondegenerate. -/
theorem nondegenerate_restrict {B : LinearMap.BilinForm F V} (hs : B.IsSymm)
    (hnd : B.Nondegenerate) {p q : Submodule F V} (hpq : IsCompl p q)
    (horth : ∀ v ∈ p, ∀ w ∈ q, B v w = 0) : (B.restrict p).Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_restrict_of_disjoint_orthogonal B hs.isRefl
    (disjoint_orthogonal hs hnd hpq horth)

/-- Symmetry of the restriction of a symmetric form. -/
theorem isSymm_restrict {B : LinearMap.BilinForm F V} (hs : B.IsSymm) (p : Submodule F V) :
    (B.restrict p).IsSymm :=
  ⟨fun v w => hs.eq v.val w.val⟩

/-- The orthogonal sum of two symmetric forms is symmetric. -/
theorem isSymm_prod {W₁ W₂ : Type*} [AddCommGroup W₁] [Module F W₁] [AddCommGroup W₂]
    [Module F W₂] {B₁ : LinearMap.BilinForm F W₁} {B₂ : LinearMap.BilinForm F W₂}
    (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm) : (prodBilinForm B₁ B₂).IsSymm :=
  ⟨fun v v' => by rw [prodBilinForm_apply, prodBilinForm_apply, hB₁.eq, hB₂.eq]⟩

/-- The orthogonal sum of two symmetric nondegenerate forms is nondegenerate. -/
theorem nondegenerate_prod {W₁ W₂ : Type*} [AddCommGroup W₁] [Module F W₁] [AddCommGroup W₂]
    [Module F W₂] {B₁ : LinearMap.BilinForm F W₁} {B₂ : LinearMap.BilinForm F W₂}
    (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm) (h₁ : B₁.Nondegenerate) (h₂ : B₂.Nondegenerate) :
    (prodBilinForm B₁ B₂).Nondegenerate := by
  have hl : LinearMap.SeparatingLeft (prodBilinForm B₁ B₂) := by
    intro v hv
    have e1 : v.1 = 0 := h₁.1 v.1 fun a => by
      have := hv (a, 0)
      rwa [prodBilinForm_apply, map_zero, add_zero] at this
    have e2 : v.2 = 0 := h₂.1 v.2 fun b => by
      have := hv (0, b)
      rwa [prodBilinForm_apply, map_zero, zero_add] at this
    exact Prod.ext e1 e2
  exact (isSymm_prod hB₁ hB₂).isRefl.nondegenerate_iff_separatingLeft.mpr hl

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F V] [TopologicalSpace V] [IsModuleTopology F V]
  [MeasurableSpace V] [BorelSpace V]

/-- The self-dual measure of an orthogonal direct sum `p ⊕ q` is the image under addition of the
product of the self-dual measures of the restricted forms. -/
theorem map_add_prod (ψ : UnitaryAdditiveCharacter F) {B : LinearMap.BilinForm F V}
    (hs : B.IsSymm) (hnd : B.Nondegenerate) {p q : Submodule F V} (hpq : IsCompl p q)
    (horth : ∀ v ∈ p, ∀ w ∈ q, B v w = 0) :
    ((pairingSelfDualMeasure ψ (B.restrict p)).prod
        (pairingSelfDualMeasure ψ (B.restrict q))).map (fun z : p × q => (z.1 : V) + z.2) =
      pairingSelfDualMeasure ψ B := by
  have horth' : ∀ w ∈ q, ∀ v ∈ p, B w v = 0 := fun w hw v hv => by
    rw [hs.eq w v]; exact horth v hv w hw
  have hndp := nondegenerate_restrict hs hnd hpq horth
  have hndq := nondegenerate_restrict hs hnd hpq.symm horth'
  have hsp := isSymm_restrict hs p
  have hsq := isSymm_restrict hs q
  have : SecondCountableTopology F :=
    Langlands.HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
  have : SecondCountableTopology p := secondCountableTopology_of_finiteDimensional F p
  have : SecondCountableTopology q := secondCountableTopology_of_finiteDimensional F q
  rw [← pairingSelfDualMeasure_prod ψ _ _ hsp hsq hndp hndq]
  have h := map_selfDualMeasure_pairing_of_modulus_eq_one ψ (prodBilinForm (B.restrict p)
    (B.restrict q)) B (isSymm_prod hsp hsq) hs (nondegenerate_prod hsp hsq hndp hndq) hnd
    (Submodule.prodEquivOfIsCompl p q hpq) (LinearEquiv.refl F _) (fun z z' => by
      change B ((z.1 : V) + z.2) ((z'.1 : V) + z'.2) = B z.1 z'.1 + B z.2 z'.2
      simp only [map_add, LinearMap.add_apply, horth _ z.1.2 _ z'.2.2, horth' _ z.2.2 _ z'.1.2,
        add_zero, zero_add])
    (by rw [LinearEquiv.det_refl, map_one])
  exact h

end Langlands.Endoscopy.LieKernel.WeylSplit
