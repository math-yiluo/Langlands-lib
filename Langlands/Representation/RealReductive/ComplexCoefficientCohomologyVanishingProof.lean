import Langlands.Representation.Archimedean.CentralWignerLemma
import Langlands.Representation.Archimedean.Kostant.Transport
import Langlands.Representation.RealReductive.AdmissibleCenterFinite
import Langlands.Representation.RealReductive.ComplexCoefficientCohomologyVanishingStatement
import Langlands.Representation.RealReductive.ComplexCoefficientDualCharacterProof
import Langlands.Representation.RealReductive.ComplexGeneralLinearCoordinatesProof
import Langlands.Representation.RealReductive.ComplexGeneralLinearEnvelopingCenterProof
import Langlands.Representation.RealReductive.ComplexGroupHarishChandraComparisonProof
import Langlands.Representation.RealReductive.IrreducibleAdmissibleCharactersProof

/-! # Proof of vanishing of finite-coefficient cohomology for `GL_n(ℂ)` -/

noncomputable section

set_option autoImplicit false

universe w w₂

namespace Langlands.RealReductive

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open Langlands.Algebra.LieEnvelopingEquiv UniversalEnvelopingAlgebra
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A central element with different scalars on the representation and on the dual
coefficient makes every relative cohomology group trivial. -/
theorem complexCoefficientCohomologyVanishing : ComplexCoefficientCohomologyVanishingStatement.{w, w₂} := by
  classical
  intro n R hR hdag F hFin ξ wt hξ hwt hDifferentiates ρF dF hF P V U hU ρ dρ hHC hNo q
  have : FiniteDimensional ℂ F.Space := hFin
  have : FiniteDimensional ℂ F.toFrechet.Space := hFin
  obtain ⟨_, _, eP, _, _, heP, hcurve, _⟩ := complexGeneralLinearCoordinates n R hR hdag
  obtain ⟨_, hAdm, hIrr, E, _, _, hE⟩ :=
    complexGroupHarishChandraComparison n R hR hdag eP heP hcurve P V U hU ρ dρ hHC
  let Φ := enveloping eP
  let dP := P.lie.comp eP.toLieHom
  let ξR := ξ.comp eP.toLieHom
  let B : harishChandraSpace R F.toFrechet →ₗ[ℂ] F.Space :=
    (harishChandraSpace R F.toFrechet).subtype
  have hB (Z : R.complexLieAlgebra) (x : harishChandraSpace R F.toFrechet) :
      B (dF Z x) = ξR Z (B x) := by
    have hOne (X : R.lieAlgebra) :
        B (dF ((1 : ℂ) ⊗ₜ[ℝ] X) x) = ξR ((1 : ℂ) ⊗ₜ[ℝ] X) (B x) := by
      change (dF ((1 : ℂ) ⊗ₜ[ℝ] X) x : F.toFrechet.Space) =
        ξ (eP ((1 : ℂ) ⊗ₜ[ℝ] X)) (x : F.toFrechet.Space)
      rw [heP, one_smul]
      exact (hasDerivAt_hilbert_exp hF X x).unique (hDifferentiates _ _ (hcurve X) x.val)
    refine TensorProduct.inductionOn
      (motive := fun Z : ℂ ⊗[ℝ] R.lieAlgebra => B (dF Z x) = ξR Z (B x))
      Z ?_ ?_
    · intro c X
      have h : c ⊗ₜ[ℝ] X = c • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      simp only [h, map_smul, LinearMap.smul_apply, hOne]
    · intro Z₁ Z₂ ih₁ ih₂
      simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
  obtain ⟨W, _, _, η, hηfin, hηirr, hηwt, hχ⟩ :=
    complexCoefficientDualCharacter n F.Space ξ wt hξ hwt
  have hdiff : ∃ (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (HarrisUnitaryLieAlgebra n Bool)))
      (b : ℂ), lift ℂ (contragredientLie ξ) z = b • 1 ∧ lift ℂ P.lie z ≠ b • 1 := by
    by_contra h
    apply hNo
    refine ⟨W, inferInstance, inferInstance, η, hηfin, hηirr, hηwt, fun z => ?_⟩
    obtain ⟨b, hbη, hb⟩ := hχ z
    refine ⟨b, hbη, ?_⟩
    by_contra hP
    exact h ⟨z, b, hb, hP⟩
  obtain ⟨z, b, hb, hne⟩ := hdiff
  let u := Φ.symm z.val
  have hu : u ∈ R.envelopingCenter := Kostant.mem_center_enveloping_symm eP z.property
  have hfix (g : ComplexGroup n) : R.envelopingAdjoint g u = u :=
    complexGeneralLinearEnvelopingCenter n R hR eP heP g u hu
  obtain ⟨a, ha⟩ :=
    ((irreducibleAdmissibleCharacters (MatrixAlgebra n) (ComplexGroup n) R V.toFrechet
      hIrr hAdm).2 ρ dρ hHC).2 u hu hfix
  rw [Algebra.algebraMap_eq_smul_one] at ha
  have haP : envelopingAction P.lie z = a • 1 := by
    have hLift := Kostant.envelopingAction_comp_enveloping eP.symm P.lie z.val
    change envelopingAction dP u = envelopingAction P.lie z at hLift
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := E.surjective x
    rw [← hLift]
    change envelopingAction dP u (E.toLinearMap y) = _
    rw [← envelopingAction_intertwine dρ dP E.toLinearMap hE, ha]
    simp
  have hbF : envelopingAction (contragredientLie dF) u = b • 1 := by
    have hDual (Z : R.complexLieAlgebra) (f : Module.Dual ℂ F.Space) :
        B.dualMap (contragredientLie ξR Z f) = contragredientLie dF Z (B.dualMap f) := by
      ext x
      change -(f (ξR Z (B x))) = -(f (B (dF Z x)))
      rw [hB]
    have hLift := Kostant.envelopingAction_comp_enveloping eP.symm (contragredientLie ξ) z.val
    change envelopingAction (contragredientLie ξR) u = lift ℂ (contragredientLie ξ) z at hLift
    apply LinearMap.ext
    intro f
    have hSurj : Function.Surjective B.dualMap :=
      LinearMap.dualMap_surjective_of_injective (harishChandraSpace R F.toFrechet).injective_subtype
    obtain ⟨f', rfl⟩ := hSurj f
    rw [← envelopingAction_intertwine (contragredientLie ξR) (contragredientLie dF)
      B.dualMap hDual, hLift, hb]
    simp
  exact subsingleton_tensorCohomology_of_ne_centralScalars R.harishChandraPair ρ ρF dρ dF
    hHC.2.2.2.2.2 hF.2.2.2.2.2 u hu
    (fun k => (R.envelopingAdjoint (k : ComplexGroup n)).toAlgHom)
    (fun k X => by
      rw [AlgEquiv.coe_toAlgHom, R.envelopingAdjoint_ι, R.harishChandraPair_ad,
        pairAdjoint_eq_complexAdjoint R])
    (fun k => hfix k) ha hbF (fun hab => hne (hab ▸ haP)) q

end Langlands.RealReductive
