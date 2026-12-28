import Langlands.Global.AdelicSpaceLocalFields
import Langlands.Global.AdelicGroupLocalPoints
import Langlands.Global.Arithmetic.KrasnerNeighborhood
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Unramified.Field

/-! # Finite extensions inside a completion tensored with the algebraic closure -/

noncomputable section

open NumberField Polynomial IntermediateField
open scoped TensorProduct

universe u

namespace Langlands.Global.GeometricLocalTensor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F K L : Type u} [Field F]

section Algebra
variable [Field K] [Algebra F K] [Field L] [Algebra K L]

/-- Test the existence of a homomorphism to a reduced Artin algebra on its field factors. -/
theorem of_fieldFactors (A : Type u) [CommRing A] [Algebra K A] [IsArtinianRing A]
    [IsReduced A] (h : ∀ m : MaximalSpectrum A, Nonempty (L →ₐ[K] A ⧸ m.asIdeal)) :
    Nonempty (L →ₐ[K] A) := by
  let e := (IsArtinianRing.equivPi A).restrictScalars K
  exact ⟨e.symm.toAlgHom.comp (AlgHom.pi fun m => (h m).some)⟩

/-- A generator satisfying a monic polynomial over the smaller field suffices. -/
theorem of_generator [CharZero F] {Ω : Type u} [Field Ω] [Algebra K Ω]
    (i : L →ₐ[K] Ω) (y : Ω) (hy : i.fieldRange = K⟮y⟯)
    (g : F[X]) (hg : g.Monic) (hr : aeval y (g.map (algebraMap F K)) = 0) :
    Nonempty (L →ₐ[K] K ⊗[F] AlgebraicClosure F) := by
  let E := g.SplittingField
  let A := K ⊗[F] E
  have : Algebra.FormallyUnramified F E := Algebra.FormallyUnramified.of_isSeparable F E
  have : IsReduced A := Algebra.FormallyUnramified.isReduced_of_field K A
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  let b : E →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let a : A →ₐ[K] K ⊗[F] AlgebraicClosure F := Algebra.TensorProduct.lTensor K b
  suffices h : Nonempty (L →ₐ[K] A) from ⟨a.comp h.some⟩
  apply of_fieldFactors
  intro m
  let D := A ⧸ m.asIdeal
  let : Field D := Ideal.Quotient.field m.asIdeal
  let j : E →ₐ[F] D := (Ideal.Quotient.mkₐ F m.asIdeal).comp Algebra.TensorProduct.includeRight
  have he : j.toRingHom.comp (algebraMap F E) = (algebraMap K D).comp (algebraMap F K) := by
    ext x
    exact (j.commutes x).trans (IsScalarTower.algebraMap_apply F K D x)
  have hs := (SplittingField.splits g).map j.toRingHom
  rw [Polynomial.map_map, he, ← Polynomial.map_map] at hs
  have hmp : ((minpoly K y).map (algebraMap K D)).Splits :=
    hs.of_dvd ((hg.map _).map _).ne_zero (Polynomial.map_dvd _ (minpoly.dvd K y hr))
  have hmin : IsIntegral K y := ⟨_, hg.map _, hr⟩
  have hh : Nonempty (K⟮y⟯ →ₐ[K] D) := by
    refine nonempty_algHom_adjoin_of_splits (F := K) (K := D) (S := {y}) ?_
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact ⟨hmin, hmp⟩
  exact ⟨hh.some.comp (i.equivFieldRange.trans (equivOfEq hy)).toAlgHom⟩

end Algebra

open FieldRealization

/-- Approximate a primitive element's minimal polynomial and apply Krasner's lemma. -/
theorem of_dense [CharZero F] [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] [Algebra F K] (hd : DenseRange (algebraMap F K))
    (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L] :
    Nonempty (L →ₐ[K] K ⊗[F] AlgebraicClosure F) := by
  let Ω := AlgebraicClosure K
  let := spectralNorm.nontriviallyNormedField K Ω
  let := spectralNorm.normedAlgebra K Ω
  let i : L →ₐ[K] Ω := IsAlgClosed.lift
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨x, hx⟩ := Field.exists_primitive_element K L
  have he : i.fieldRange = K⟮i x⟯ := by
    rw [AlgHom.fieldRange_eq_map, ← hx, adjoin_map, Set.image_singleton]
  have hsep : IsSeparable K (i x) := Algebra.IsSeparable.isSeparable K _
  obtain ⟨g, hg, hn, hc⟩ :=
    Polynomial.exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hd
      (minpoly.monic hsep.isIntegral) (coefficientRadius_pos (K := K) (i x))
  obtain ⟨y, hr, hy⟩ := exists_root_adjoin_eq_of_coeff_lt (i x) hsep
    (IsAlgClosed.splits _) _ (hg.map (algebraMap F K)) (by rw [natDegree_map, hn]) hc
    (IsAlgClosed.splits _)
  exact of_generator i y (he.trans hy) g hg hr

/-- Every finite extension of a nonarchimedean completion embeds in the local tensor. -/
theorem finite [NumberField F] (v : FinitePlace F)
    (L : Type u) [Field L] [Algebra (FiniteCompletion F v) L]
    [FiniteDimensional (FiniteCompletion F v) L] :
    Nonempty (L →ₐ[FiniteCompletion F v] FiniteCompletion F v ⊗[F] AlgebraicClosure F) := by
  let := AdelicSpaceLocalFields.normedField (𝓞 F) F v
  let := AdelicSpaceLocalFields.completeSpace (𝓞 F) F v
  let := AdelicSpaceLocalFields.isUltrametricDist (𝓞 F) F v
  exact of_dense (v.denseRange_algebraMap F) L

/-- At a real place the geometric coefficient ring already contains a square root of −1. -/
theorem of_real [Field K] [Algebra F K] (e : K ≃+* ℝ)
    (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L] :
    Nonempty (L →ₐ[K] K ⊗[F] AlgebraicClosure F) := by
  let A := K ⊗[F] AlgebraicClosure F
  let : Algebra K ℂ := ((algebraMap ℝ ℂ).comp e.toRingHom).toAlgebra
  let : Algebra ℝ A := ((algebraMap K A).comp e.symm.toRingHom).toAlgebra
  let b : AlgebraicClosure F →ₐ[F] A := Algebra.TensorProduct.includeRight
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure F) (by decide : 0 < 2)
  let f := Complex.liftAux (b i) (by rw [← map_mul, ← pow_two, hi, map_neg, map_one])
  let a : ℂ →ₐ[K] A := {
    f.toRingHom with
    commutes' x := by
      change f (algebraMap ℝ ℂ (e x)) = _
      rw [f.commutes]
      change algebraMap K A (e.symm (e x)) = _
      rw [e.symm_apply_apply] }
  exact ⟨a.comp (IsAlgClosed.lift : L →ₐ[K] ℂ)⟩

/-- Every finite extension of an archimedean completion embeds in the local tensor. -/
theorem infinite [NumberField F] (v : InfinitePlace F)
    (L : Type u) [Field L] [Algebra (InfiniteCompletion F v) L]
    [FiniteDimensional (InfiniteCompletion F v) L] :
    Nonempty (L →ₐ[InfiniteCompletion F v] InfiniteCompletion F v ⊗[F] AlgebraicClosure F) := by
  rcases v.isReal_or_isComplex with hr | hc
  · exact of_real (InfinitePlace.Completion.ringEquivRealOfIsReal hr) L
  · let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hc
    let : Algebra (InfiniteCompletion F v) ℂ := e.toRingHom.toAlgebra
    let a : ℂ →ₐ[InfiniteCompletion F v] InfiniteCompletion F v :=
      { e.symm.toRingHom with commutes' := e.symm_apply_apply }
    exact ⟨Algebra.TensorProduct.includeLeft.comp (a.comp (IsAlgClosed.lift : L →ₐ[InfiniteCompletion F v]
      ℂ))⟩

/-- A choice of embedding over the completion for each finite local extension. -/
def embedding [NumberField F] (v : Place F)
    (L : Type u) [Field L] [a : Algebra (placeCompletion F v) L]
    [h : Module.Finite (placeCompletion F v) L] :
    L →ₐ[placeCompletion F v] placeCompletion F v ⊗[F] AlgebraicClosure F := by
  cases v with
  | inl w => exact (@infinite F _ _ w L _ a h).some
  | inr w => exact (@finite F _ _ w L _ a h).some

end Langlands.Global.GeometricLocalTensor
