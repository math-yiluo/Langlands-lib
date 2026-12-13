import Langlands.BaseChange.Unitary.SimilitudeTorusCyclicDescent
import Langlands.BaseChange.EtaleUnitaryNorm

/-! # Cyclic descent for the norm resolution over fields -/

noncomputable section

open scoped TensorProduct

namespace Langlands.BaseChange.Unitary

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {k L : Type} [Field k] [Field L] [Algebra k L] [FiniteDimensional k L]
  [Algebra.IsSeparable k L] {σ : L ≃ₐ[k] L} {l : ℕ}

theorem cyclicTensorHilbert90_artinian (A : Type) [CommRing A] [Algebra k A]
    [IsReduced A] [IsArtinianRing A] (h : IsCyclicAlgebra σ l) :
    CyclicTensorHilbert90 A σ := by
  classical
  intro x hx
  let : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  let e := residueTensorEquiv (F := k) A L
  let E := (Units.mapEquiv e.toMulEquiv).trans MulEquiv.piUnits
  let f (I : MaximalSpectrum A) := Ideal.Quotient.mkₐ k I.asIdeal
  have he (y : (A ⊗[k] L)ˣ) (I : MaximalSpectrum A) :
      E y I = Units.map (Algebra.TensorProduct.map (f I) (AlgHom.id k L)).toMonoidHom y := by
    apply Units.ext
    change e y.val I = Algebra.TensorProduct.map (f I) (AlgHom.id k L) y.val
    induction y.val with
    | tmul _ _ => rfl
    | add z w hz hw => rw [map_add, map_add, Pi.add_apply, hz, hw]
  have hs (I : MaximalSpectrum A) : ∃ y, y / cyclicTensorSigma (A ⧸ I.asIdeal) σ y = E x I := by
    let : Field (A ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
    apply cyclicTensorHilbert90_field h
    rw [he]
    exact (CentralSimple.norm_baseChange_naturality (Module.finBasis k L) (f I) x.val).trans
      (by rw [hx, map_one])
  choose y hy using hs
  obtain ⟨z, rfl⟩ := E.surjective y
  refine ⟨z, E.injective ?_⟩
  rw [map_div]
  funext I
  rw [Pi.div_apply, ← hy I, he (cyclicTensorSigma A σ z), cyclicTensorSigma_naturality, ← he]

theorem cyclicTensorHilbert90_extension (F T : Type) [Field F] [Algebra k F]
    [Field T] [Algebra k T] [FiniteDimensional k T] [Algebra.IsSeparable k T]
    (h : IsCyclicAlgebra σ l) : CyclicTensorHilbert90 (T ⊗[k] F) σ := by
  let : Algebra.FormallyUnramified k T := Algebra.FormallyUnramified.of_isSeparable k T
  let : IsReduced (F ⊗[k] T) := Algebra.FormallyUnramified.isReduced_of_field F _
  let : IsArtinianRing (F ⊗[k] T) := IsArtinianRing.of_finite F _
  exact CyclicTensorHilbert90.of_equiv (Algebra.TensorProduct.comm k T F)
    (cyclicTensorHilbert90_artinian _ h)

namespace SimilitudeTorus

theorem resolutionDescent_field (F K P : Type) [Field F] [Algebra k F] [Field K] [Field P]
    [Algebra k K] [Algebra K P] [Algebra k P] [IsScalarTower k K P]
    [FiniteDimensional k K] [FiniteDimensional k P] [Algebra.IsSeparable k K]
    [Algebra.IsSeparable k P] (h : IsCyclicAlgebra σ l) : ResolutionDescent k K P L F σ l :=
  ⟨ambientCyclicDescent h (cyclicTensorHilbert90_extension F P h) (cyclicTensorHilbert90_field h),
    fixedCyclicDescent h (cyclicTensorHilbert90_extension F K h)⟩

end SimilitudeTorus
end Langlands.BaseChange.Unitary
