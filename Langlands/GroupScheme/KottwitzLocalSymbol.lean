import Langlands.GroupScheme.KottwitzRankSignLocalStatement
import Langlands.GroupScheme.KottwitzHilbertProduct
import Langlands.KTheory.HilbertNormResidueRingEquiv
import Langlands.KTheory.HilbertNormResidueQuadraticProof
import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.ShrinkTransport

/-! # From the arithmetic quadratic Hilbert symbol to the binary norm test -/

noncomputable section
open NumberField IsDedekindDomain
open scoped Classical

namespace Langlands.GroupScheme.KottwitzHilbert
open LocalClassField

variable {K S : Type*} [Field K] [Field S]

lemma normSign_equiv (e : K ≃+* S) (a b : Kˣ) :
    normSign a b = normSign (Units.map e.toMonoidHom a) (Units.map e.toMonoidHom b) := by
  have h : (∃ x y : K, x ^ 2 - (a : K) * y ^ 2 = (b : K)) ↔
      ∃ x y : S, x ^ 2 - e (a : K) * y ^ 2 = e (b : K) := by
    constructor
    · rintro ⟨x, y, hxy⟩
      exact ⟨e x, e y, by simpa only [map_sub, map_mul, map_pow] using congrArg e hxy⟩
    · rintro ⟨x, y, hxy⟩
      exact ⟨e.symm x, e.symm y, by simpa only [map_sub, map_mul, map_pow,
        RingEquiv.symm_apply_apply] using congrArg e.symm hxy⟩
  unfold normSign
  exact if_congr h rfl rfl

lemma normSign_eq_hilbertSymbol {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [NeZero (2 : L)] (a b : Lˣ) :
    normSign a b = hilbertSymbol L a b := by
  unfold normSign
  split
  · exact ((hilbertSymbol_eq_one_iff a b).mpr ‹_›).symm
  · exact ((hilbertSymbol_eq_neg_one_iff a b).mpr ‹_›).symm

/-- Comparison on an arbitrary characteristic-zero nonarchimedean local field. -/
theorem sign_hilbertNormResidue [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    (hζ : (primitiveRoots 2 K).Nonempty) (a b : Kˣ) :
    sign (KTheory.hilbertNormResidue hζ a b) = normSign a b := by
  let : Small.{0} K := LocalFieldTheory.smallLocalField K
  let : ValuativeRel (Shrink.{0} K) := LocalFieldTheory.shrinkLocalFieldValuativeRel K
  have : IsNonarchimedeanLocalField (Shrink.{0} K) :=
    LocalFieldTheory.shrinkLocalField_isNonarchimedeanLocalField K
  let e : K ≃+* Shrink.{0} K := (Shrink.ringEquiv K).symm
  have : CharZero (Shrink.{0} K) := RingHom.charZero e.symm.toRingHom
  have hζ' := KTheory.primitiveRoots_nonempty_of_injective e.toRingHom e.injective hζ
  have h := KTheory.hilbertNormResidue_ringEquiv e (Shrink.homeomorph K).continuous
    (Shrink.homeomorph K).symm.continuous hζ hζ' a b
  rw [normSign_equiv e, normSign_eq_hilbertSymbol]
  apply Units.ext
  apply Int.cast_injective (α := Shrink.{0} K)
  rw [← KTheory.hilbertNormResidue_quadratic hζ', h, ← map_intCast e, sign_cast]
  rfl

attribute [local instance] Langlands.ClassFieldTheory.Global.Artin.completionValuativeRel
  Langlands.ClassFieldTheory.Global.Artin.completionLocalField

variable {F : Type*} [Field F] [NumberField F]

set_option maxHeartbeats 1000000 in
/-- Evaluate a number-field finite symbol on the valuation model of the completion. -/
theorem finite_eq_normSign (v : HeightOneSpectrum (𝓞 F)) (a b : Fˣ) :
    finite v a b = normSign (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a)
      (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom b) := by
  let L := (HeightOneSpectrum.adicAbv F v).Completion
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  let i := Units.map (algebraMap F L).toMonoidHom
  let j := Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom
  let e : L ≃ₐ[F] v.adicCompletion F := relativeFinitePlaceCompletionAlgEquiv v
  have he (u : Fˣ) : Units.map e.toRingEquiv.toMonoidHom (i u) = j u :=
    Units.ext (e.commutes (u : F))
  have hs : finite v a b = sign (KTheory.hilbertNormResidue
      (KTheory.primitiveRoots_finitePlaceCompletion_nonempty (twoRoots F) v) (i a) (i b)) := by
    apply Units.ext
    apply Int.cast_injective (α := L)
    unfold finite
    rw [← map_intCast (algebraMap F L), sign_cast, sign_cast]
    exact KTheory.algebraMap_finiteHilbertSymbol (twoRoots F) v a b
  rw [hs, sign_hilbertNormResidue, normSign_equiv e.toRingEquiv, he, he]

lemma coefficient_map (f : K →+* S) (x : K) :
    Units.map f.toMonoidHom (coefficient x) = coefficient (f x) := by
  by_cases h : x = 0
  · simp [h, coefficient]
  · apply Units.ext
    simp [coefficient, h, (map_ne_zero f).mpr h]

/-- Transport the entire relative expression before changing the diagonals. -/
theorem relative_finite (v : HeightOneSpectrum (𝓞 F)) {m n : ℕ} (a : Fin m → F) (b : Fin n → F) :
    relative (finite v) a b = relative normSign (algebraMap F (v.adicCompletion F) ∘ a)
      (algebraMap F (v.adicCompletion F) ∘ b) := by
  simp only [relative, hasse, Function.comp_apply, finite_eq_normSign, coefficient_map]

end Langlands.GroupScheme.KottwitzHilbert
