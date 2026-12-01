import Langlands.Automorphic.DivisionMemberGammaFactor

/-! # Comparison of the local gamma factors on `Ω` of summands with the same components off `Ω`

Let `E` be a number field, `A` a central division algebra of dimension `n² = (r + 1)²` over `E`
and `G' = Aˣ` its unit group scheme. Fix a finite set `Ω` of finite places, charts
`E_p ⊗ A ≃ M_n(E_p)` and characters `χ_p` of the spherical Hecke algebras of `GL_n(E_p)` at the
finite places `p ∉ Ω`, and an irreducible representation `σ` of `G'(E_∞)` on a Hilbert space.
`IsOutsideComponentsMember hG' Ω s χ σ T` says that `T` is an irreducible closed invariant
subspace of `L²([G'])` with spherical Hecke character `χ_p` at every finite `p ∉ Ω` and
containing an isometric `G'(E_∞)`-equivariant copy of `σ`.

The proposition `DivisionOutsideComponentsGammaComparisonStatement` asserts that for any two such
subspaces `T` and `T₁` and any nonzero local gamma factors `γ_w` of `T` and `γ₁_w` of `T₁` at the
places `w ∈ Ω` (`IsMemberGammaFactor`, for fixed additive characters `ψ_w`), the products
`∏_{w ∈ Ω} γ_w(q_w^(-t))` and `∏_{w ∈ Ω} γ₁_w(q_w^(-t))` agree up to a nonzero constant factor
for all large real `t`.

This is the comparison of global functional equations in the proof of the Lemma of
Deligne–Kazhdan–Vignéras 1984, B.1.e (printed p. 80), for the group `GL(1, A)`. It uses the
global functional equation: Godement–Jacquet 1972, Corollary 13.8 (printed p. 179), for the
summands that are not one-dimensional. For a one-dimensional summand, spanned by a character
`f`, Weil's Poisson summation argument (*Basic Number Theory*, Chapter VII, §5, and Chapter XI,
§2) with `f` inserted gives the functional equation of its global zeta integrals, and the
derivation of Corollary 13.8 then applies. For a large finite set `S` of places, the product
over `S` of the local factors `ε(s, T_v, ψ_v) L(1 - s, T̃_v) / L(s, T_v)` for a global additive
character is, up to a nonzero constant, the quotient `L^S(s, T) / L^S(1 - s, T̃)` of partial
`L`-functions, and the components of `T` and `T₁` outside `Ω` are isomorphic. A change of the
local additive characters or of the Haar measures, and the sign in Godement–Jacquet's local
functional equation, multiply the local gamma factors of `T` and `T₁` at `w` by the same
function of `s`, up to nonzero constants. The module states the proposition and contains no
proof. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.Global Langlands.GroupScheme Langlands.HarmonicAnalysis
  Langlands.Automorphic.DiscreteHeckeIsolation Langlands.RankinSelberg

/-- The closed subspace `T` of `L²([G'])` is a summand with the prescribed components outside
`Ω`: it is an irreducible subrepresentation of the right regular representation, it has spherical
Hecke character `χ p hp` for `divisionL2LocalAction hG' p (s p hp)` at every finite place
`p ∉ Ω`, and some linear isometry `H → L²([G'])` with values in `T` intertwines `σ` with the
right translations by the points of `G'(E_∞)`. -/
def IsOutsideComponentsMember {E : Type} [Field E] [NumberField E] {r : ℕ}
    {A : Type} [Ring A] [Algebra E A] [FiniteDimensional E A]
    (hG' : IsConnectedReductive (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))
    (Ω : Finset (Langlands.Global.FinitePlace E))
    (s : ∀ p : Langlands.Global.FinitePlace E, p ∉ Ω →
      (FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
        Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p)))
    (χ : ∀ p : Langlands.Global.FinitePlace E, p ∉ Ω →
      (Unramified.SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ))
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Representation ℂ (InfiniteAdelicGroupPoints E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))) H)
    (T : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))))) : Prop :=
  Langlands.Analysis.IsIrreducibleSubrepresentation
      (RestrictionSplitCentre.canonicalL2RightAction E
        (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
        centralSplitTorusCharacter hG') T ∧
    (∀ (p : Langlands.Global.FinitePlace E) (hp : p ∉ Ω),
      HasSphericalHeckeCharacterOn (divisionL2LocalAction hG' p (s p hp)) T (χ p hp)) ∧
    ∃ f : H →ₗᵢ[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
        (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))),
      (∀ x : H, f x ∈ T) ∧
      ∀ (g : InfiniteAdelicGroupPoints E
          (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))) (x : H),
        f (σ g x) =
          RestrictionSplitCentre.canonicalL2RightAction E
            (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
            centralSplitTorusCharacter hG'
            (AdelicGroupPoints.ofInfinite E
              (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) g) (f x)

/-- **The local gamma factors on `Ω` of two summands with the same components off `Ω` have
proportional products** (after Deligne–Kazhdan–Vignéras 1984, B.1.e, and Godement–Jacquet 1972,
Corollary 13.8). Let `E` be a number field, `r : ℕ`, and `A` a central division algebra over `E`
of dimension `(r + 1)²` whose unit group scheme `G'` is connected reductive. Let `Ω` be a finite
set of finite places, `s p hp` charts `E_p ⊗[E] A ≃ M_{r+1}(E_p)` and `χ p hp` characters of the
spherical Hecke algebra of `GL_{r+1}(E_p)` at the finite places `p ∉ Ω`, `σ` a representation of
`G'(E_∞)` on a complex Hilbert space `H` without closed invariant subspaces other than `0` and
`H ≠ 0`, and `ψ w` a nontrivial unitary additive character of `E_w` for every finite place `w`.
Let `T` and `T₁` be summands with these components outside `Ω` (`IsOutsideComponentsMember`), and
let `gam w` and `gam₁ w` be nonzero local gamma factors of `T` and `T₁` at every `w ∈ Ω` for
`ψ w` and the degree `r + 1` (`IsMemberGammaFactor`). Then there is a nonzero constant `c` such
that, for all sufficiently large real `t`,
`∏_{w ∈ Ω} gam w (q_w^(-t)) = c ∏_{w ∈ Ω} gam₁ w (q_w^(-t))`, where `q_w` is the residue cardinality
of `E_w` and the rational functions are evaluated by `RatFunc.eval`. -/
def DivisionOutsideComponentsGammaComparisonStatement : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (r : ℕ)
    (A : Type) [Ring A] [Algebra E A] [FiniteDimensional E A],
      Algebra.IsCentral E A → Module.finrank E A = (r + 1) ^ 2 →
      (∀ a : A, a ≠ 0 → IsUnit a) →
      ∀ (hG' : IsConnectedReductive (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))
        (Ω : Finset (Langlands.Global.FinitePlace E))
        (s : ∀ p : Langlands.Global.FinitePlace E, p ∉ Ω →
            (FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
              Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p)))
          (χ : ∀ p : Langlands.Global.FinitePlace E, p ∉ Ω →
            (Unramified.SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ))
          (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
          (σ : Representation ℂ (InfiniteAdelicGroupPoints E
            (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))) H),
          Langlands.Analysis.IsIrreducibleSubrepresentation σ ⊤ →
          ∀ (ψ : ∀ w : Langlands.Global.FinitePlace E,
              UnitaryAdditiveCharacter (FiniteCompletion E w))
            (T T₁ : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
              (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))))
            (gam gam₁ : Langlands.Global.FinitePlace E → RatFunc ℂ),
            IsOutsideComponentsMember hG' Ω s χ σ T →
            IsOutsideComponentsMember hG' Ω s χ σ T₁ →
            (∀ w ∈ Ω, gam w ≠ 0 ∧ IsMemberGammaFactor hG' w (ψ w) (r + 1) T (gam w)) →
            (∀ w ∈ Ω, gam₁ w ≠ 0 ∧ IsMemberGammaFactor hG' w (ψ w) (r + 1) T₁ (gam₁ w)) →
            ∃ c : ℂ, c ≠ 0 ∧ ∀ᶠ t : ℝ in Filter.atTop,
              ∏ w ∈ Ω, (gam w).eval (RingHom.id ℂ)
                  (spectralPoint (CompletionPadic.topologicalData w).residueCardinality t) =
                c * ∏ w ∈ Ω, (gam₁ w).eval (RingHom.id ℂ)
                  (spectralPoint (CompletionPadic.topologicalData w).residueCardinality t)

end Langlands.Automorphic.DivisionHeckeClass
