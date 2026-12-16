import Langlands.Cohomology.Profinite.Dimension.Procyclic

/-!
# Continuous first cohomology and torsion coinvariants

A smooth module need not be torsion. Torsion of the class in the coinvariants
is the condition on the value at a generator of a continuous one-cocycle.
-/

namespace Langlands.ProfiniteCohomology

universe u

/-- A positive partial norm of `a` along the powers of `σ` vanishes. -/
def HasVanishingNorm {k G : Type u} [CommRing k] [Group G] (A : Rep.{u} k G)
    (σ : G) (a : A) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∑ i ∈ Finset.range n, A.ρ (σ ^ i) a = 0

/-- The possible values at `σ` of continuous cocycles, and the image in the
coinvariants of evaluation on continuous cohomology. -/
def H1EvalTorsionStatement : Prop :=
  ∀ (k G : Type u) [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (σ : G), IsZHatGenerator σ →
    ∀ (A : Rep.{u} k G) [IsSmoothRep A],
      (∀ a : A,
        ((∃ z : cocycles A 1, cocycleFun A z (fun _ => σ) = a) ↔ HasVanishingNorm A σ a) ∧
        (HasVanishingNorm A σ a ↔ IsOfFinAddOrder
          (Submodule.Quotient.mk a : A ⧸ LinearMap.range (A.ρ σ - 1)))) ∧
      (∀ y : A ⧸ LinearMap.range (A.ρ σ - 1),
        y ∈ Set.range (H1Eval A σ).hom ↔ IsOfFinAddOrder y)

end Langlands.ProfiniteCohomology
