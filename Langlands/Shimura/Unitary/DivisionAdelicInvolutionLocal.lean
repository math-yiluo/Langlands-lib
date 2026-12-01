import Langlands.Shimura.Unitary.DivisionAdelicInvolutionSemilinear
import Langlands.Global.AdelicLocalInclusion

/-! # Local components of Clozel's involution

Complex conjugation `c` of the CM field `E` carries the completion of `E` at the place `c(p)`
onto the completion at `p`. Together with the semilinear involution of the division algebra it
induces an isomorphism `θ_p : G(E_{c(p)}) ≃* G(E_p)`. Clozel's involution `θ` of `G(𝔸_E)`
has these isomorphisms as its local components: the `p`-component of `θ x` is `θ_p` applied to
the `c(p)`-component of `x`, and `θ` carries the copy of `G(E_{c(p)})` inside `G(𝔸_E)` to the
copy of `G(E_p)` by `θ_p`. Here `c(p)` is the place `finitePlaceEquiv c p`, the pullback of
`p` along `c`. -/

noncomputable section
set_option autoImplicit false

open CategoryTheory NumberField
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme Langlands.Shimura
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

set_option backward.isDefEq.respectTransparency false

variable {E₀ E A : Type} [Field E₀] [NumberField E₀] [IsTotallyReal E₀]
  [Field E] [NumberField E] [IsTotallyComplex E]
  [Algebra E₀ E] [Algebra.IsQuadraticExtension E₀ E]
  [Ring A] [Algebra E₀ A] [Algebra E A] [IsScalarTower E₀ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E₀ E A n)

local notation "Gd" => divisionGroup (E := E) (A := A)

variable (E₀) in
/-- The finite place `c(p)` of `E` conjugate to `p` under complex conjugation. -/
abbrev conjFinitePlace (p : Langlands.Global.FinitePlace E) : Langlands.Global.FinitePlace E :=
  finitePlaceEquiv (cmConjugation E₀ E).toRingEquiv p

variable (E₀) in
/-- The infinite place `c(w)` of `E` conjugate to `w` under complex conjugation. -/
abbrev conjInfinitePlace (w : Langlands.Global.InfinitePlace E) : Langlands.Global.InfinitePlace E :=
  infinitePlaceEquiv (cmConjugation E₀ E).toRingEquiv w

omit [NumberField E₀] [IsScalarTower E₀ E A] in
theorem isConjCompatible_finiteCompletionEquiv (p : Langlands.Global.FinitePlace E) :
    (semilinearInvolution D).IsConjCompatible
      (finiteCompletionEquiv (cmConjugation E₀ E).toRingEquiv p).toRingHom := fun e =>
  finiteCompletionEquiv_coe (cmConjugation E₀ E).toRingEquiv p e

omit [NumberField E₀] [IsScalarTower E₀ E A] in
theorem isConjCompatible_infiniteCompletionEquiv (w : Langlands.Global.InfinitePlace E) :
    (semilinearInvolution D).IsConjCompatible
      (infiniteCompletionEquiv (cmConjugation E₀ E).toRingEquiv w).toRingHom := fun e =>
  infiniteCompletionMap_coe (cmConjugation E₀ E).toRingEquiv.toRingHom w e

variable [FiniteDimensional E A]

/-- The local component `θ_p : G(E_{c(p)}) ≃* G(E_p)` of Clozel's involution at a finite
place `p`. -/
def divisionLocalInvolution (p : Langlands.Global.FinitePlace E) :
    PlaceGroupPoints E Gd (.inr (conjFinitePlace E₀ p)) ≃* PlaceGroupPoints E Gd (.inr p) :=
  (semilinearInvolution D).pointsEquiv (Module.finBasis E A)
    (finiteCompletionEquiv (cmConjugation E₀ E).toRingEquiv p)
    (isConjCompatible_finiteCompletionEquiv D p)

/-- The local component of Clozel's involution at an infinite place `w`. -/
def divisionInfiniteLocalInvolution (w : Langlands.Global.InfinitePlace E) :
    PlaceGroupPoints E Gd (.inl (conjInfinitePlace E₀ w)) ≃* PlaceGroupPoints E Gd (.inl w) :=
  (semilinearInvolution D).pointsEquiv (Module.finBasis E A)
    (infiniteCompletionEquiv (cmConjugation E₀ E).toRingEquiv w)
    (isConjCompatible_infiniteCompletionEquiv D w)

variable [Algebra E₀ (Adeles E)] [IsScalarTower E₀ E (Adeles E)]

/-- The `p`-component of `θ x` is `θ_p` applied to the `c(p)`-component of `x`. -/
theorem atPlace_divisionAdelicInvolution_finite (p : Langlands.Global.FinitePlace E)
    (x : AdelicGroupPoints E Gd) :
    AdelicGroupPoints.atPlace E Gd (.inr p) (divisionAdelicInvolution D x) =
      divisionLocalInvolution D p
        (AdelicGroupPoints.atPlace E Gd (.inr (conjFinitePlace E₀ p)) x) := by
  rw [divisionAdelicInvolution_apply]
  exact (semilinearInvolution D).affinePointMap_pointsEquiv (Module.finBasis E A)
    (isConjCompatible_adelesConj D) (isConjCompatible_finiteCompletionEquiv D p)
    (adeleProjection E (.inr (conjFinitePlace E₀ p))) (adeleProjection E (.inr p))
    (fun _ => rfl) x

/-- The `w`-component of `θ x` at an infinite place is the local component applied to the
`c(w)`-component of `x`. -/
theorem atPlace_divisionAdelicInvolution_infinite (w : Langlands.Global.InfinitePlace E)
    (x : AdelicGroupPoints E Gd) :
    AdelicGroupPoints.atPlace E Gd (.inl w) (divisionAdelicInvolution D x) =
      divisionInfiniteLocalInvolution D w
        (AdelicGroupPoints.atPlace E Gd (.inl (conjInfinitePlace E₀ w)) x) := by
  rw [divisionAdelicInvolution_apply]
  exact (semilinearInvolution D).affinePointMap_pointsEquiv (Module.finBasis E A)
    (isConjCompatible_adelesConj D) (isConjCompatible_infiniteCompletionEquiv D w)
    (adeleProjection E (.inl (conjInfinitePlace E₀ w))) (adeleProjection E (.inl w))
    (fun _ => rfl) x

/-- Clozel's involution carries the copy of `G(E_{c(p)})` inside `G(𝔸_E)` onto the copy of
`G(E_p)`, by the local component `θ_p`. -/
theorem divisionAdelicInvolution_ofPlace (p : Langlands.Global.FinitePlace E)
    (g : PlaceGroupPoints E Gd (.inr (conjFinitePlace E₀ p))) :
    divisionAdelicInvolution D (AdelicGroupPoints.ofPlace E Gd (.inr (conjFinitePlace E₀ p)) g) =
      AdelicGroupPoints.ofPlace E Gd (.inr p) (divisionLocalInvolution D p g) := by
  apply AdelicGroupPoints.ext_atPlace
  rintro (w | p')
  · rw [atPlace_divisionAdelicInvolution_infinite,
      AdelicGroupPoints.atPlace_ofPlace_of_ne _ _ _ _ Sum.inl_ne_inr, map_one,
      AdelicGroupPoints.atPlace_ofPlace_of_ne _ _ _ _ Sum.inl_ne_inr]
  · by_cases h : p' = p
    · subst h
      rw [atPlace_divisionAdelicInvolution_finite, AdelicGroupPoints.atPlace_ofPlace_same,
        AdelicGroupPoints.atPlace_ofPlace_same]
    · have h' : (Sum.inr (conjFinitePlace E₀ p') : Place E) ≠ .inr (conjFinitePlace E₀ p) :=
        fun hc => h ((finitePlaceEquiv _).injective (Sum.inr_injective hc))
      rw [atPlace_divisionAdelicInvolution_finite,
        AdelicGroupPoints.atPlace_ofPlace_of_ne _ _ _ _ h', map_one,
        AdelicGroupPoints.atPlace_ofPlace_of_ne _ _ _ _ (fun hc => h (Sum.inr_injective hc))]

/-- The pullback along `θ_p` of a representation restricted along the copy of `G(E_p)` is
the restriction along the copy of `G(E_{c(p)})` of the pullback along `θ`. -/
theorem divisionAdelicInvolution_comp_ofPlace (p : Langlands.Global.FinitePlace E) :
    (divisionAdelicInvolution D).toMonoidHom.comp
        (AdelicGroupPoints.ofPlace E Gd (.inr (conjFinitePlace E₀ p))) =
      (AdelicGroupPoints.ofPlace E Gd (.inr p)).comp (divisionLocalInvolution D p).toMonoidHom :=
  MonoidHom.ext (divisionAdelicInvolution_ofPlace D p)

end Langlands.Shimura.HarrisClozel
