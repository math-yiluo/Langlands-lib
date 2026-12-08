import Langlands.Representation.Archimedean.GKModule
import Langlands.Representation.RealReductive.HarishChandraModule

/-!
# `K`-finite vectors of admissible Fréchet representations

For a linear real reductive group `R : RealReductiveGroup 𝔸 G` with `K = R.maximalCompact`,
and a Fréchet representation `π` of `G` on `V = π.Space` that is admissible for `K`
(`IsAdmissibleLC π.action K`), this module states `AdmissibleFiniteVectorsSmoothStatement`:

* (i) every `K`-finite vector is smooth, so the Harish-Chandra space `V_K ∩ V^∞` is all of
  `V_K` (Borel–Wallach 2000, 0.2.4, printed p. 3; Knapp 1986, Proposition 8.5, printed
  p. 208);
* (ii) for every Harish-Chandra module `(ρ, dπ)` of `π` (`IsHarishChandraModuleOf`), `π` is
  topologically irreducible exactly when `(ρ, dπ)` is an irreducible `(𝔤_ℂ, K)`-module
  (Knapp 1986, Corollary 8.11, printed p. 212);
* (iii) for such `(ρ, dπ)`, `W ↦ W ∩ V_K` and `U ↦ closure U` are mutually inverse bijections
  between the closed `G`-invariant subspaces of `V` and the `(𝔤_ℂ, K)`-submodules of the
  Harish-Chandra module (Knapp 1986, Corollary 8.10, printed p. 212).

Knapp proves (ii) and (iii) for a linear connected reductive group acting on a Hilbert space
with `K` acting unitarily; the statement here has no connectedness, inner-type, unitarity or
Hilbert space hypothesis. The module does not prove the statement;
`AdmissibleFiniteVectorsSmooth.md` explains the route.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-- **`K`-finite vectors of an admissible Fréchet representation are smooth, and the
Harish-Chandra module detects irreducibility and closed invariant subspaces**
(Borel–Wallach 2000, 0.2.4, printed p. 3; Knapp 1986, Proposition 8.5, printed p. 208,
Corollaries 8.10–8.11, printed p. 212). For every linear real reductive group
`R : RealReductiveGroup 𝔸 G`, with `K = R.maximalCompact`, and every Fréchet representation
`π` of `G` on `V = π.Space` with `IsAdmissibleLC π.action K`:

* (i) the `K`-finite vectors `V_K` are smooth vectors, and `harishChandraSpace R π = V_K`;

and for every `ρ`, `dπ` with `IsHarishChandraModuleOf R π ρ dπ`, writing `ι` for the inclusion
of `harishChandraSpace R π` into `V`:

* (ii) `π` is topologically irreducible if and only if `(ρ, dπ)` is an irreducible
  `(𝔤_ℂ, K)`-module;
* (iii) for every closed `G`-invariant subspace `W` of `V`, the subspace `ι⁻¹ W` is stable under
  every `ρ k` and every `dπ X`, and the closure of its image `W ∩ V_K` is `W`; for every
  subspace `U` of `harishChandraSpace R π` stable under every `ρ k` and every `dπ X`, the
  closure of `ι U` in `V` is `G`-invariant and its preimage under `ι` is `U`. -/
def AdmissibleFiniteVectorsSmoothStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G) (π : FrechetRepresentation.{v, w} G),
    IsAdmissibleLC π.action R.maximalCompact →
      -- (i) `V_K ⊆ V^∞`, so the Harish-Chandra space `V_K ∩ V^∞` is `V_K`.
      (Langlands.Archimedean.kFiniteVectors π.linearRepresentation R.maximalCompact ≤
          smoothVectorsFrechet R π ∧
        harishChandraSpace R π =
          Langlands.Archimedean.kFiniteVectors π.linearRepresentation R.maximalCompact) ∧
      ∀ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π))
        (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π)),
        IsHarishChandraModuleOf R π ρ dπ →
          -- (ii) Irreducibility of `π` and of its Harish-Chandra module agree.
          (IsTopologicallyIrreducibleLC π.action ↔
            Langlands.Archimedean.IsIrreducibleGKModule ρ dπ) ∧
          -- (iii) From closed `G`-invariant subspaces to `(𝔤_ℂ, K)`-submodules and back.
          (∀ W : Submodule ℂ π.Space, IsClosed (W : Set π.Space) →
            (∀ (g : G), ∀ w ∈ W, π.action g w ∈ W) →
              ((∀ (k : R.maximalCompact), ∀ x ∈ W.comap (harishChandraSpace R π).subtype,
                  ρ k x ∈ W.comap (harishChandraSpace R π).subtype) ∧
                (∀ (X : R.complexLieAlgebra), ∀ x ∈ W.comap (harishChandraSpace R π).subtype,
                  dπ X x ∈ W.comap (harishChandraSpace R π).subtype)) ∧
              ((W.comap (harishChandraSpace R π).subtype).map
                  (harishChandraSpace R π).subtype).topologicalClosure = W) ∧
          (∀ U : Submodule ℂ (harishChandraSpace R π),
            (∀ (k : R.maximalCompact), ∀ x ∈ U, ρ k x ∈ U) →
            (∀ (X : R.complexLieAlgebra), ∀ x ∈ U, dπ X x ∈ U) →
              (∀ (g : G), ∀ w ∈ (U.map (harishChandraSpace R π).subtype).topologicalClosure,
                  π.action g w ∈ (U.map (harishChandraSpace R π).subtype).topologicalClosure) ∧
              (U.map (harishChandraSpace R π).subtype).topologicalClosure.comap
                  (harishChandraSpace R π).subtype = U)

end Langlands.RealReductive
