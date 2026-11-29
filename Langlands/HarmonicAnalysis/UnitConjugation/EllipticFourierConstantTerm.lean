import Langlands.HarmonicAnalysis.UnitConjugation.EllipticElement
import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicFourier
import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicOrbitChange
import Langlands.Galois.Local.AbsoluteDefinitions
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! # Vanishing parabolic constant terms for Fourier transforms of elliptic tests -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer

open Filter Function MeasureTheory Set Module
open scoped _root_.Topology

universe u v

variable (F : Type u) [Field F] {A : Type v} [Ring A] [Algebra F A] {e : A}

local notation "Levi" => Subalgebra.centralizer F (Set.singleton e)
local notation "Upper" => offDiagonalCorner F e

private theorem upperCornerAdjoint_sub_smul_idempotent (he : IsIdempotentElem e)
    (y : Levi) (t : F) :
    upperCornerAdjoint F (y - t • ⟨e, (mem_centralizer_singleton_iff F).2 rfl⟩) =
      upperCornerAdjoint F y - t • (LinearMap.id : Module.End F Upper) := by
  ext z
  have hl : e * (z : A) = z := by
    obtain ⟨w, hw⟩ := z.property
    simpa only [← hw, cornerProjection_apply, mul_assoc] using
      congrArg (fun a : A => a * (w * (1 - e))) he.eq
  have hr : (z : A) * e = 0 := by
    obtain ⟨w, hw⟩ := z.property
    rw [← hw, cornerProjection_apply, mul_assoc, (idempotent_mul_rules he).2.1, mul_zero]
  change (upperCornerAdjoint F (y - t • (⟨e, _⟩ : Levi)) z : A) =
    (upperCornerAdjoint F y z : A) - t • (z : A)
  rw [upperCornerAdjoint_apply, upperCornerAdjoint_apply]
  change ((y : A) - t • e) * (z : A) - (z : A) * ((y : A) - t • e) =
    (y : A) * (z : A) - (z : A) * (y : A) - t • (z : A)
  rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hl, hr, smul_zero, sub_zero]
  abel

private theorem eq_zero_add_upperCorner_of_support_elliptic
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [FiniteDimensional F A] [TopologicalSpace A] [IsModuleTopology F A]
    (he : IsIdempotentElem e) (hne : e ∉ Subalgebra.center F A)
    (f : SchwartzBruhat A) (hf : support (f : A → ℂ) ⊆ {x | IsEllipticElement x})
    (y : Levi) (z : Upper) : f ((y : A) + (z : A)) = 0 := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : ContinuousSMul F A := IsModuleTopology.toContinuousSMul F A
  let : IsTopologicalAddGroup A := IsModuleTopology.isTopologicalAddGroup F A
  let E : Levi := ⟨e, (mem_centralizer_singleton_iff F).2 rfl⟩
  let p := (upperCornerAdjoint F y).charpoly
  have hp : p ≠ 0 := (LinearMap.charpoly_monic _).ne_zero
  have hroot : ∀ᶠ t : F in 𝓝[≠] (0 : F), ¬ p.IsRoot t :=
    (Polynomial.eventually_cofinite_not_isRoot hp).filter_mono (nhdsNE_le_cofinite 0)
  have hzero : ∀ᶠ t : F in 𝓝[≠] (0 : F), f ((y : A) - t • e + (z : A)) = 0 := by
    filter_upwards [hroot] with t ht
    let w : Levi := y - t • E
    have hno : ¬ (upperCornerAdjoint F w).HasEigenvalue 0 := by
      rw [show upperCornerAdjoint F w = _ from upperCornerAdjoint_sub_smul_idempotent F he y t,
        Module.End.hasEigenvalue_sub_iff, zero_add, Module.End.hasEigenvalue_iff_isRoot_charpoly]
      exact ht
    have hsurj : Surjective (upperCornerAdjoint F w) := by
      apply LinearMap.injective_iff_surjective.mp
      exact LinearMap.ker_eq_bot.mp
        (((LinearMap.not_hasEigenvalue_zero_tfae (upperCornerAdjoint F w)).out 1 5).mp hno)
    obtain ⟨a, ha⟩ := hsurj z
    have hconj :
        (((upperCornerUnit F he a)⁻¹ : Aˣ) : A) * (w : A) * (upperCornerUnit F he a : A) =
          (w : A) + (z : A) := by
      rw [upperCornerUnit_inv_conj, ← upperCornerAdjoint_apply, ha]
    change f ((w : A) + (z : A)) = 0
    by_contra h
    have hw : IsEllipticElement (w : A) := by
      apply (isEllipticElement_conj_iff (upperCornerUnit F he a)⁻¹ (w : A)).mp
      rw [inv_inv, hconj]
      exact hf h
    exact hne (Subalgebra.mem_center_iff.mpr fun b =>
      (hw e he ((mem_centralizer_singleton_iff F).mp w.property) b).symm)
  have hcont : Continuous (fun t : F => f ((y : A) - t • e + (z : A))) :=
    f.continuous.comp ((continuous_const.sub (continuous_id.smul continuous_const)).add_const _)
  have hcont₀ := hcont.continuousWithinAt (s := ({0} : Set F)ᶜ) (x := (0 : F))
  have hlim : Tendsto (fun t : F => f ((y : A) - t • e + (z : A))) (𝓝[≠] (0 : F))
      (𝓝 (f ((y : A) + (z : A)))) := by
    unfold ContinuousWithinAt at hcont₀
    simpa only [zero_smul, sub_zero] using hcont₀
  have hzero' : (fun t : F => f ((y : A) - t • e + (z : A))) =ᶠ[𝓝[≠] (0 : F)] fun _ => 0 :=
    hzero
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hzero'.symm)

/-- A test supported on elliptic elements and its Fourier transform have zero upper
constant term for every noncentral idempotent. -/
def EllipticFourierConstantTermStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [TopologicalSpace A]
    [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A],
    haveI : T2Space A := t2Space_of_finiteDimensional F A
    ∀ (e : A) (he : IsIdempotentElem e), e ∉ Subalgebra.center F A →
      ∀ (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B)
        (μ : AdditiveHaarMeasure A) (ν : Measure (offDiagonalCorner F e)) [ν.IsAddHaarMeasure]
        (f : SchwartzBruhat A), support (f : A → ℂ) ⊆ {x | IsEllipticElement x} →
        parabolicConstantTerm F he ν f = 0 ∧
        parabolicConstantTerm F he ν (pairingFourierSB ψ hB.isSymm hB.nondegenerate μ f) = 0

theorem ellipticFourierConstantTerm : EllipticFourierConstantTermStatement.{u, v} := by
  intro F _ _ _ _ _ A _ _ _ _ _ _ _
  have : T2Space A := t2Space_of_finiteDimensional F A
  intro e he hne ψ B hB μ ν _ f hf
  have : IsModuleTopology F (Subalgebra.centralizer F ({e} : Set A)) :=
    isModuleTopology_submodule (Subalgebra.centralizer F ({e} : Set A)).toSubmodule
  have hvanish : parabolicConstantTerm F he ν f = 0 := by
    ext y
    rw [parabolicConstantTerm_apply]
    simp only [eq_zero_add_upperCorner_of_support_elliptic F he hne f hf, integral_zero]
    rfl
  obtain ⟨μM, hμM⟩ := idempotentParabolicFourier F e he ψ B hB μ ν
  refine ⟨hvanish, ?_⟩
  rw [hμM f, hvanish]
  ext y
  rw [pairingFourierSB_apply]
  simp

end Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer
