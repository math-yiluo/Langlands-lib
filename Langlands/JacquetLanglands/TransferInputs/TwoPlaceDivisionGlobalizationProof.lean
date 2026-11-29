import Langlands.Algebra.BrauerDivisionUniqueness
import Langlands.ClassFieldTheory.Local.LocalDivisionBrauerOrder
import Langlands.JacquetLanglands.TransferInputs.ArchimedeanSplitCharts
import Langlands.JacquetLanglands.TransferInputs.TwoPlaceBrauerProfile
import Langlands.JacquetLanglands.TransferInputs.TwoPlaceCompletionModel
import Langlands.JacquetLanglands.TransferInputs.TwoPlaceDivisionGlobalization
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Field.Shrink

/-! # Proof of the two-place globalization of a local division algebra -/

noncomputable section

universe u

namespace Langlands.JacquetLanglands

open NumberField hiding FinitePlace
open Global Langlands.Brauer Langlands.CentralDivision ClassFieldTheory.Local
open scoped TensorProduct

private def semilinearOfScalarCompatibility {P F C D : Type*}
    [Field P] [Field F] [Ring C] [Ring D] [Algebra P C] [Algebra F D]
    (e : P ≃+* F) (f : C ≃+* D)
    (hf : ∀ x : P, f (algebraMap P C x) = algebraMap F D (e x)) :
    haveI := RingHomInvPair.of_ringEquiv e
    haveI := RingHomInvPair.symm (↑e : P →+* F) (e.symm : F →+* P)
    C ≃ₛₗ[(↑e : P →+* F)] D := by
  haveI := RingHomInvPair.of_ringEquiv e
  haveI := RingHomInvPair.symm (↑e : P →+* F) (e.symm : F →+* P)
  exact { f.toAddEquiv with
    map_smul' := fun x c => by
      change f (x • c) = (e x) • f c
      simp only [Algebra.smul_def, map_mul, hf] }

/-- The invariant of the given division algebra determines the first
completed factor of a two-place global division algebra. -/
theorem twoPlaceDivisionGlobalization : TwoPlaceDivisionGlobalizationStatement.{u} := by
  intro F _ _ _ _ _ D _ _ _ _ _ _ n hd
  obtain ⟨K, fieldK, numberK, complexK, v, w, r, e, hvw, hvr, hwr, he, he'⟩ :=
    exists_totallyComplex_completion F
  let : Field K := fieldK
  let : NumberField K := numberK
  let : IsTotallyComplex K := complexK
  let P := FiniteCompletion K v
  have := RingHomInvPair.of_ringEquiv e
  have := RingHomInvPair.symm (↑e : P →+* F) (e.symm : F →+* P)
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  have hn : 0 < n := by
    have h := Module.finrank_pos (R := F) (M := D)
    rw [hd, pow_two] at h
    exact Nat.pos_of_mul_pos_left h
  let : Small.{0} F := small_of_surjective e.surjective
  let : Small.{0} D := small_of_injective (Module.finBasis F D).equivFun.injective
  let D₀ := Shrink.{0} D
  let shrinkEquiv : D₀ ≃ₐ[F] D := Shrink.algEquiv F D
  let : Algebra P D₀ :=
    ((algebraMap F D₀).comp e.toRingHom).toAlgebra' fun x => Algebra.commutes (e x)
  have shrScalar (x : P) : shrinkEquiv (algebraMap P D₀ x) = algebraMap F D (e x) :=
    shrinkEquiv.commutes (e x)
  let shrLinear := semilinearOfScalarCompatibility e shrinkEquiv.toRingEquiv shrScalar
  let : FiniteDimensional P D₀ := Module.Finite.of_surjective
    shrLinear.symm.toLinearMap shrLinear.symm.surjective
  have hdim : Module.finrank P D₀ = n ^ 2 :=
    (Algebra.finrank_eq_of_equiv_equiv e shrinkEquiv.toRingEquiv
      (RingHom.ext fun x => (shrScalar x).symm)).trans hd
  let : Algebra.IsCentral P D₀ := ⟨fun x hx => by
    have hx' : x ∈ Subalgebra.center F D₀ := hx
    have hxD : shrinkEquiv x ∈ Subalgebra.center F D :=
      (MulEquivClass.apply_mem_center_iff shrinkEquiv).mpr hx'
    obtain ⟨s, hs⟩ := (Algebra.IsCentral.mem_center_iff F).mp hxD
    obtain ⟨t, rfl⟩ := e.surjective s
    exact Algebra.mem_bot.mpr ⟨t, shrinkEquiv.injective ((shrScalar t).trans hs.symm)⟩⟩
  let a := localBrauerInvariant P (classOf (divisionAlgebraCSA P D₀))
  have ha : addOrderOf a = n :=
    (addOrderOf_injective (localBrauerInvariant P).toAddMonoidHom
      (localBrauerInvariant P).injective _).trans
        (addOrderOf_localDivisionClass P D₀ (hdim.trans (pow_two n)))
  obtain ⟨A, hA, hdiv, hv, _, hvDiv, hwDiv, hsplit⟩ :=
    exists_twoPlaceDivisionAlgebra v w hvw hn a ha
  let C := P ⊗[K] A
  let Csa := Langlands.Brauer.baseChange P A
  let : DivisionRing C := DivisionRing.ofIsUnitOrEqZero
    fun x => (em (x = 0)).elim Or.inr fun hx => Or.inl (hvDiv x hx)
  let : Algebra.IsCentral P C := inferInstanceAs (Algebra.IsCentral P Csa)
  let : FiniteDimensional P C := inferInstanceAs (FiniteDimensional P Csa)
  have hclass : classOf (divisionAlgebraCSA P C) = classOf (divisionAlgebraCSA P D₀) := by
    apply (localBrauerInvariant P).injective
    exact hv
  obtain ⟨g⟩ := nonempty_algEquiv_of_divisionClass_eq C D₀ hclass
  let f := g.toRingEquiv.trans shrinkEquiv.toRingEquiv
  have hf (x : P) : f (algebraMap P C x) = algebraMap F D (e x) :=
    (congrArg shrinkEquiv (g.commutes x)).trans (shrScalar x)
  let fLinear := semilinearOfScalarCompatibility e f hf
  let : TopologicalSpace C := moduleTopology P C
  let : IsModuleTopology P C := ⟨rfl⟩
  have := IsModuleTopology.toContinuousAdd F D
  have := IsModuleTopology.toContinuousAdd P C
  have hcont : Continuous f :=
    IsModuleTopology.continuous_of_linearMapₛₗ he fLinear.toLinearMap
  have hcont' : Continuous f.symm :=
    IsModuleTopology.continuous_of_linearMapₛₗ he' fLinear.symm.toLinearMap
  exact ⟨K, fieldK, numberK, complexK, v, w, r, A, e, f, hvw, hvr, hwr, hA, hdiv,
    hvDiv, hwDiv, hsplit, nonempty_infiniteAdeleMatrixChart A hA,
    he, he', ⟨hcont, hcont'⟩, hf⟩

end Langlands.JacquetLanglands
