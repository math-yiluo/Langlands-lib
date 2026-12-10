import Langlands.Representation.RealReductive.AlgebraicMinimalPrincipalSeriesSubrepresentationStatement
import Langlands.Representation.RealReductive.TensoringFunctor

/-! # Shifting the exponent of a minimal principal series by a finite-dimensional module -/

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-- **Every minimal principal series is a quotient of one deep in the positive chamber tensored
with a finite-dimensional module** (Wallach 1988, Proposition 5.5.5 and its proof, printed
p. 155). Let `R` be a linear real reductive group of inner type, `P` a minimal parabolic pair
and `d` the data of a minimal principal series. Then there are:

* the data `d'` of a second minimal principal series for `P` whose exponent `ν'` has
  `Re (ν' - ρ)` strictly positive on the trace-form duals of the positive roots
  (`ν' - ρ ∈ P.positiveConeTranslate 0`);
* a finite-dimensional space `E = ℂⁿ` with a representation `ρ_E` of `K = R.maximalCompact` and
  an action `π_E` of `𝔤_ℂ = R.complexLieAlgebra`;
* a surjective linear map `T` from the tensor product of the Harish-Chandra space of `d'` with
  `E` onto the Harish-Chandra space of `d`;

such that, for every Harish-Chandra module structure `Y` on the Harish-Chandra space of `d` and
`Y'` on that of `d'`, the map `T` carries the tensor product actions
`tensorKRepresentation Y'.compactAction ρ_E` and `tensorLieAction Y'.lieAction π_E` to the
actions of `Y`. -/
def MinimalPrincipalSeriesShiftStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G), R.IsInnerType →
    ∀ (P : ParabolicPair R), P.IsMinimal →
    ∀ (d : MinimalPrincipalSeriesData.{u, v, w} P),
      ∃ d' : MinimalPrincipalSeriesData.{u, v, w} P,
        d'.exponent - ParabolicPair.ComplexDual.ofReal (P := P) P.rho ∈
            P.positiveConeTranslate 0 ∧
          ∃ (n : ℕ) (ρE : Representation ℂ R.maximalCompact (Fin n → ℂ))
            (πE : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (Fin n → ℂ))
            (T : (harishChandraSpace R d'.frechetRepresentation ⊗[ℂ] (Fin n → ℂ)) →ₗ[ℂ]
              harishChandraSpace R d.frechetRepresentation),
            Function.Surjective T ∧
              ∀ (Y : d.HarishChandraModule) (Y' : d'.HarishChandraModule),
                (∀ (k : R.maximalCompact)
                    (t : harishChandraSpace R d'.frechetRepresentation ⊗[ℂ] (Fin n → ℂ)),
                    T (tensorKRepresentation Y'.compactAction ρE k t) =
                      Y.compactAction k (T t)) ∧
                  ∀ (Z : R.complexLieAlgebra)
                    (t : harishChandraSpace R d'.frechetRepresentation ⊗[ℂ] (Fin n → ℂ)),
                    T (tensorLieAction Y'.lieAction πE Z t) = Y.lieAction Z (T t)

end Langlands.RealReductive
