import Langlands.Stabilization.Descent.DescentCentralLift
import Langlands.Stabilization.TwistedElliptic.ClassicalHasse
import Langlands.GroupScheme.Rational.NumberFieldHasseKernelGaloisProof

/-! # Adjoint localization in the cohomology of descent -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj
open Langlands.Galois Langlands.Endoscopy.TwistedConjugacy Langlands.Endoscopy.StableOrbit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

namespace Langlands.Stabilization.Descent.AdjointLocalization

open GroupScheme NumberFieldHasseKernel DescentInclusion

variable {F : Type} [Field F] [NumberField F] (A : GroupScheme (Spec (CommRingCat.of F)))

local notation "Γ" => Gal(AlgebraicClosure F/F)

section Field

variable {L : Type} [Field L] [Algebra F L] (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure L)
local notation "Δ" => Gal(AlgebraicClosure L/L)

/-- Equivariance of extension of geometric points along a place embedding. -/
theorem extend_smul (σ : Δ) (x : GeometricPoints A) :
    Lie.affineMap A j (decompositionMonoidHom L j σ • x) =
      σ • (Lie.affineMap A j x : ClosurePoints A L) := by
  change Lie.affineMap A j (Lie.affineMap A (decompositionMonoidHom L j σ).toAlgHom x) =
    Lie.affineMap A (σ.restrictScalars F).toAlgHom (Lie.affineMap A j x)
  rw [← Lie.affineMap_comp, ← Lie.affineMap_comp]
  exact congrArg (fun u => Lie.affineMap A u x) (AlgHom.ext (decompositionMonoidHom_apply j σ))

/-- The descent restriction on locally constant classes with change of coefficients. -/
def localize (x : LocallyConstantH1 Γ (GeometricPoints A)) :
    LocallyConstantH1 Δ (ClosurePoints A L) :=
  restrictClass (decompositionMonoidHom L j) (decompositionHom L j).continuous
    (Lie.affineMap A j) (extend_smul A j) x

theorem localize_val (x : LocallyConstantH1 Γ (GeometricPoints A))
    (z : Endoscopy.TwistedConjugacy.Cocycle Γ (GeometricPoints A))
    (hz : Quotient.mk _ z = x.val) :
    (localize A j x).val = Quotient.mk _
      (restrictCocycle (decompositionMonoidHom L j) (Lie.affineMap A j) (extend_smul A j) z) := by
  obtain ⟨c, hc⟩ := x
  change Quotient.mk _ z = c at hz
  subst c
  rfl

/-- Neutrality after restriction is the local coboundary equation for the same
representative as in the torsor Hasse kernel. -/
theorem localize_neutral_iff (x : LocallyConstantH1 Γ (GeometricPoints A))
    (z : Endoscopy.TwistedConjugacy.Cocycle Γ (GeometricPoints A))
    (hz : Quotient.mk _ z = x.val) :
    (localize A j x).val = neutral Δ (ClosurePoints A L) ↔ IsLocallyTrivialAt A L j z := by
  rw [localize_val A j x z hz, neutral, Quotient.eq]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, fun σ => ?_⟩
    have h := ha σ
    change 1 = a⁻¹ * Lie.affineMap A j (z.val (decompositionMonoidHom L j σ)) * σ • a at h
    rw [← mul_inv_eq_iff_eq_mul, one_mul, eq_inv_mul_iff_mul_eq] at h
    exact h.symm
  · rintro ⟨a, ha⟩
    refine ⟨a, fun σ => ?_⟩
    change 1 = a⁻¹ * Lie.affineMap A j (z.val (decompositionMonoidHom L j σ)) * σ • a
    rw [ha, inv_mul_cancel_left, inv_mul_cancel]

end Field

/-- The locally constant global classes neutral at the finite and real places. -/
def kernel : Set (LocallyConstantH1 Γ (GeometricPoints A)) :=
  {x | (∀ v : HeightOneSpectrum (𝓞 F),
    (localize A ((PlaceEmbeddings.standard F).finite v) x).val = neutral _ _) ∧
    ∀ w : InfinitePlace F, w.IsReal →
      (localize A ((PlaceEmbeddings.standard F).infinite w) x).val = neutral _ _}

theorem mem_kernel_iff (x : LocallyConstantH1 Γ (GeometricPoints A)) :
    x ∈ kernel A ↔ x.val ∈ GaloisKernel A := by
  constructor
  · rintro ⟨hv, hw⟩
    obtain ⟨z, hloc, hz⟩ := x.property
    exact ⟨z, hloc, hz, fun v => (localize_neutral_iff A _ x z hz).mp (hv v),
      fun w h => (localize_neutral_iff A _ x z hz).mp (hw w h)⟩
  · rintro ⟨z, _, hz, hv, hw⟩
    exact ⟨fun v => (localize_neutral_iff A _ x z hz).mpr (hv v),
      fun w h => (localize_neutral_iff A _ x z hz).mpr (hw w h)⟩

/-- Identify the kernel of the descent restrictions with the torsor Hasse kernel. -/
def hasseEquiv [IsAffineHom A.X.hom] [Smooth A.X.hom] : kernel A ≃ NumberFieldHasseKernel F A := by
  let e : NumberFieldHasseKernel F A ≃ GaloisKernel A :=
    (Equiv.ofInjective _ (numberFieldHasseKernelGalois F A).1).trans
      (Equiv.subtypeEquivProp (numberFieldHasseKernelGalois F A).2)
  refine Equiv.trans ?_ e.symm
  exact {
    toFun := fun x => ⟨x.val.val, (mem_kernel_iff A x.val).mp x.property⟩
    invFun := fun c => ⟨⟨c.val, by
      obtain ⟨z, hl, he, _⟩ := c.property
      exact ⟨z, hl, he⟩⟩, (mem_kernel_iff A _).mpr c.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- The local-global implication needed for the adjoint quotient in VII.7.3. -/
theorem adjoint (hA : IsAdjoint A) (x : LocallyConstantH1 Γ (GeometricPoints A))
    (hv : ∀ v : HeightOneSpectrum (𝓞 F),
      (localize A ((PlaceEmbeddings.standard F).finite v) x).val = neutral _ _)
    (hw : ∀ w : InfinitePlace F, w.IsReal →
      (localize A ((PlaceEmbeddings.standard F).infinite w) x).val = neutral _ _) :
    x.val = neutral Γ (GeometricPoints A) := by
  let := hA.isSemisimple.isConnectedReductive.isAffineHom
  let := hA.isSemisimple.isConnectedReductive.smooth
  let := TwistedElliptic.hasse_of_adjoint hA
  let z : Endoscopy.TwistedConjugacy.Cocycle Γ (GeometricPoints A) :=
    ⟨fun _ => 1, fun _ _ => by simp⟩
  let y : LocallyConstantH1 Γ (GeometricPoints A) :=
    ⟨neutral Γ (GeometricPoints A), z, IsLocallyConstant.const 1, rfl⟩
  have hy : y ∈ kernel A := by
    apply (mem_kernel_iff A y).mpr
    refine ⟨z, IsLocallyConstant.const 1, rfl, fun v => ⟨1, fun σ => ?_⟩,
      fun w _ => ⟨1, fun σ => ?_⟩⟩ <;> simp [z]
  have e : (⟨x, hv, hw⟩ : kernel A) = ⟨y, hy⟩ :=
    (hasseEquiv A).injective (Subsingleton.elim _ _)
  exact congrArg (fun c : kernel A => c.val.val) e

end Langlands.Stabilization.Descent.AdjointLocalization
