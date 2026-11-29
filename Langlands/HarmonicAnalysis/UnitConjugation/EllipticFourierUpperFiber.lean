import Langlands.HarmonicAnalysis.UnitConjugation.CompactConjugationFourier
import Langlands.HarmonicAnalysis.UnitConjugation.EllipticFourierConstantTerm

/-! # Complete upper fibers of conjugated elliptic Fourier tests -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer

open Function MeasureTheory Set

universe u v

/-- A Fourier-transformed elliptic test integrates to zero on each complete
regular upper-corner conjugation fiber, including after a fixed outer conjugation. -/
def EllipticFourierUpperFiberStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A]
    [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A],
    letI : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
    ∀ (e : A) (he : IsIdempotentElem e), e ∉ Subalgebra.center F A →
      ∀ (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A)
        (hB : IsInvariantPairing B) (μ : AdditiveHaarMeasure A)
        (ν : Measure (offDiagonalCorner F e)) [ν.IsAddHaarMeasure]
        (f : SchwartzBruhat A), support (f : A → ℂ) ⊆ {x | IsEllipticElement x} →
        ∀ (b : Aˣ) (y : Subalgebra.centralizer F (Set.singleton e)), (y : A) ∈ regularSet F A →
          (∫ z : offDiagonalCorner F e,
            pairingFourierSB ψ hB.isSymm hB.nondegenerate μ f
              (conjugationHomeomorph b (((upperCornerUnit F he z)⁻¹ : Aˣ).val *
                (y : A) * (upperCornerUnit F he z).val)) ∂ν) = 0

theorem ellipticFourierUpperFiber : EllipticFourierUpperFiberStatement.{u, v} := by
  intro F _ _ _ _ _ A _ _ _ _ _ _ _
  let : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  have : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  have : T2Space A := t2Space_of_finiteDimensional F A
  intro e he hne ψ B hB μ ν _ f hf b y hy
  let U := offDiagonalCorner F e
  have : IsModuleTopology F U := isModuleTopology_submodule U
  let L := LinearEquiv.ofBijective (upperCornerAdjoint F y)
    (upperCornerAdjoint_bijective_of_mem_regularSet F he y hy)
  let E : U ≃L[F] U :=
    { L with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap L.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap L.symm.toLinearMap }
  let ν' := ν.map E
  have : ν'.IsAddHaarMeasure := E.isAddHaarMeasure_map ν
  let f' := Hecke.TestFunction.pullback (conjugationHomeomorph b⁻¹).symm f
  have hf' : support (f' : A → ℂ) ⊆ {x | IsEllipticElement x} := by
    intro x hx
    have hx' : f (conjugationHomeomorph b x) ≠ 0 := by
      simpa only [f', support, mem_ofPred_eq, Hecke.TestFunction.pullback_apply,
        conjugationHomeomorph_symm, inv_inv] using hx
    exact (isEllipticElement_conj_iff b x).1 (hf hx')
  have hConstantTerm := (ellipticFourierConstantTerm F A e he hne ψ B hB μ ν' f' hf').2
  have hFourier := pairingFourierSB_pullback_conjugation ψ hB μ b⁻¹ f
  let fHat := pairingFourierSB ψ hB.isSymm hB.nondegenerate μ f
  let G (z : U) := fHat (conjugationHomeomorph b ((y : A) + (z : A)))
  have hZero : (∫ z, G z ∂ν') = 0 := by
    have h := congrArg (fun g : SchwartzBruhat (Subalgebra.centralizer F (Set.singleton e)) =>
      g y) hConstantTerm
    rw [parabolicConstantTerm_apply] at h
    change (∫ z : U, (pairingFourierSB ψ hB.isSymm hB.nondegenerate μ f')
      ((y : A) + (z : A)) ∂ν') = 0 at h
    simpa only [f', hFourier, Hecke.TestFunction.pullback_apply,
      conjugationHomeomorph_symm, inv_inv, G, fHat] using h
  have hE : MeasurePreserving E ν ν' := ⟨E.continuous.measurable, rfl⟩
  have hChange := hE.integral_comp E.toHomeomorph.toMeasurableEquiv.measurableEmbedding G
  change (∫ z : U,
    fHat (conjugationHomeomorph b (((upperCornerUnit F he z)⁻¹ : Aˣ).val * (y : A) *
      (upperCornerUnit F he z).val)) ∂ν) = 0
  simp_rw [upperCornerUnit_inv_conj, ← upperCornerAdjoint_apply]
  exact hChange.trans hZero

end Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer
