import Langlands.Automorphic.DivisionMemberGammaExistsStatement
import Langlands.Automorphic.SimpleAlgebraGammaExistsStatement
import Langlands.Automorphic.DivisionMemberLocalComponentStatement
import Langlands.Algebra.CentralSimpleScalarExtension

/-! # Local gamma factors of the summands of `L²([G'])` from the simple-algebra theorem

The theorem `divisionMemberGammaExists_of_premises` proves `DivisionMemberGammaExistsStatement`
from two propositions.

* `SimpleAlgebraGammaExistsStatement`, the existence of gamma factors over `p`-adic fields that
  follows from Godement–Jacquet's Theorem 3.3. For an irreducible admissible representation `π`
  of the units of a central simple algebra `B` over a finite extension of `ℚ_p`, it gives a
  nonzero rational function `gam` and an additive Haar measure on `B` such that `gam` is a gamma
  factor (`IsSimpleGammaFactor`) for the span of the coefficients of `π`
  (`biSmoothMatrixCoefficients`), extended by `0` off the units. The functional equation is
  asserted for the pairs of shifted zeta integrals that converge absolutely on a right half-plane
  and have rational continuations (`HasShiftedSimpleZetaValue`). The proposition does not assert
  the convergence, the continuation or the form of the factors `L` and `ε`, which Theorem 3.3
  also contains.
* `DivisionMemberLocalComponentStatement`, a separate premise on the summands of `L²([G'])`: the
  coefficients at a finite place `w` of an irreducible summand `T` restrict on
  `G'(E_w) = (E_w ⊗[E] A)ˣ` to elements of the span of the coefficients of one irreducible
  admissible representation of `(E_w ⊗[E] A)ˣ`.

The proposition `DivisionMemberGammaExistsReductionStatement` states this implication, and
`divisionMemberGammaExistsReduction` proves it. The module does not prove the two premises.

The completion `E_w` is the `p`-adic field `CompletionPadic.padicField w` with its own topology
(`CompletionPadic.topologicalData w`), and `E_w ⊗[E] A` is a central simple `E_w`-algebra of
dimension `(r + 1)²` (`Langlands.CentralSimple.isSimpleRing_baseChange`,
`Langlands.CentralSimple.isCentral_baseChange`, `Module.finrank_baseChange`). The coefficients of
`T` at `w` vanish off the units of `E_w ⊗[E] A` by definition (`placeCoefficient`), so by the
second premise they lie in the set of functions for which `SimpleAlgebraGammaExistsStatement`
gives the gamma factor. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.Global Langlands.GroupScheme Langlands.HarmonicAnalysis Langlands.GodementJacquet

/-- A nontrivial ring in which every nonzero element is a unit is simple. -/
theorem isSimpleRing_of_forall_ne_zero_isUnit {A : Type*} [Ring A] [Nontrivial A]
    (h : ∀ a : A, a ≠ 0 → IsUnit a) : IsSimpleRing A := by
  refine IsSimpleRing.of_eq_bot_or_eq_top fun J => or_iff_not_imp_left.2 fun hJ => ?_
  rw [← J.one_mem_iff]
  by_contra h1
  refine hJ (eq_bot_iff.2 fun x hx => ?_)
  rw [TwoSidedIdeal.mem_bot]
  by_contra hx0
  obtain ⟨u, rfl⟩ := h x hx0
  exact h1 (by simpa using J.mul_mem_left (↑u⁻¹ : A) _ hx)

section Local

variable {E : Type} [Field E] [NumberField E] {r : ℕ}
  {A : Type} [Ring A] [Algebra E A] [FiniteDimensional E A]

/-- At a finite place `w`, the gamma factor of an irreducible admissible representation `π` of
`(E_w ⊗[E] A)ˣ` given by `SimpleAlgebraGammaExistsStatement` is a gamma factor of every
submodule `T` of `L²([G'])` whose coefficients at `w` restrict on the units to elements of the
span of the coefficients of `π`. -/
theorem exists_isMemberGammaFactor_of_coefficients (hS1 : SimpleAlgebraGammaExistsStatement)
    (hcen : Algebra.IsCentral E A) (hrank : Module.finrank E A = (r + 1) ^ 2)
    (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (hG' : IsConnectedReductive (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))
    (w : Langlands.Global.FinitePlace E) (ψ : UnitaryAdditiveCharacter (FiniteCompletion E w))
    (T : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))))
    {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (FiniteCompletion E w ⊗[E] A)ˣ V)
    (hadm : letI : TopologicalSpace (FiniteCompletion E w ⊗[E] A) :=
      moduleTopology (FiniteCompletion E w) (FiniteCompletion E w ⊗[E] A)
      Langlands.IsAdmissible π)
    (hirr : π.IsIrreducible)
    (hcoef : letI : TopologicalSpace (FiniteCompletion E w ⊗[E] A) :=
      moduleTopology (FiniteCompletion E w) (FiniteCompletion E w ⊗[E] A)
      ∀ f ∈ memberCoefficients hG' w T,
        (fun u : (FiniteCompletion E w ⊗[E] A)ˣ => f u) ∈ biSmoothMatrixCoefficients π) :
    ∃ gam : RatFunc ℂ, gam ≠ 0 ∧ IsMemberGammaFactor hG' w ψ (r + 1) T gam := by
  have : Nontrivial A := by
    apply Module.nontrivial_of_finrank_pos (R := E)
    rw [hrank]
    positivity
  have : IsSimpleRing A := isSimpleRing_of_forall_ne_zero_isUnit hdiv
  have hsB : IsSimpleRing (FiniteCompletion E w ⊗[E] A) :=
    Langlands.CentralSimple.isSimpleRing_baseChange E A (FiniteCompletion E w)
  have hcB : Algebra.IsCentral (FiniteCompletion E w) (FiniteCompletion E w ⊗[E] A) :=
    Langlands.CentralSimple.isCentral_baseChange E A (FiniteCompletion E w)
  have hrB : Module.finrank (FiniteCompletion E w) (FiniteCompletion E w ⊗[E] A) =
      (r + 1) ^ 2 := by
    rw [Module.finrank_baseChange]
    exact hrank
  obtain ⟨gam, hgam, meas, hHaar, hγ⟩ :=
    hS1 (CompletionPadic.residuePrime w) (CompletionPadic.padicField w)
      (CompletionPadic.topologicalData w) (r + 1) (FiniteCompletion E w ⊗[E] A) hcB hsB hrB ψ
      V π hadm hirr
  refine ⟨gam, hgam, meas, hHaar, fun Φ f hf => hγ Φ f ?_⟩
  obtain ⟨y, hy, z, hz, hys, hzs, rfl⟩ := hf
  refine ⟨hcoef _ ⟨y, hy, z, hz, hys, hzs, rfl⟩, fun x hx => ?_⟩
  simp [placeCoefficient, hx]

end Local

-- Keep the unit group scheme opaque, so that unification compares its arguments.
set_option allowUnsafeReducibility true in
attribute [local irreducible] FiniteAlgebraUnits.groupScheme

/-- The two premises imply `DivisionMemberGammaExistsStatement`: by
`DivisionMemberLocalComponentStatement`, the coefficients at `w` of an irreducible summand `T` of
`L²([G'])` lie in the span of the coefficients of one irreducible admissible representation `π`
of `(E_w ⊗[E] A)ˣ`, and `exists_isMemberGammaFactor_of_coefficients` gives the gamma factor. -/
theorem divisionMemberGammaExists_of_premises
    (hS1 : SimpleAlgebraGammaExistsStatement) (hS2 : DivisionMemberLocalComponentStatement) :
    DivisionMemberGammaExistsStatement :=
  fun E _ _ r A _ _ _ hcen hrank hdiv hG' w ψ T hT =>
    (hS2 E r A hcen hrank hdiv hG' w T hT).elim fun _ h => h.elim fun _ h => h.elim fun _ h =>
      h.elim fun π h => exists_isMemberGammaFactor_of_coefficients hS1 hcen hrank hdiv hG' w ψ T π
        h.1 h.2.1 h.2.2

/-- `SimpleAlgebraGammaExistsStatement` and `DivisionMemberLocalComponentStatement` together
imply `DivisionMemberGammaExistsStatement`. -/
def DivisionMemberGammaExistsReductionStatement : Prop :=
  SimpleAlgebraGammaExistsStatement → DivisionMemberLocalComponentStatement →
    DivisionMemberGammaExistsStatement

/-- `DivisionMemberGammaExistsReductionStatement` holds, by
`divisionMemberGammaExists_of_premises`. -/
theorem divisionMemberGammaExistsReduction : DivisionMemberGammaExistsReductionStatement :=
  fun hS1 hS2 => divisionMemberGammaExists_of_premises hS1 hS2

end Langlands.Automorphic.DivisionHeckeClass
