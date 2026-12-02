# Linear independence of the distinct characters of a finite family

Module `Langlands.Representation.Character.RangeLinearIndependence`.

## Statement

`Langlands.Character.linearIndependent_range_distribution`. Let `G` be a group in `Type` with
a topology for which it is a Hausdorff, locally compact and totally disconnected topological
group, with its Borel σ-algebra, and let `μ` be a regular Haar measure on `G`. Let `K` be a
finite type and, for each `k : K`, let `ρ k` be an irreducible admissible representation of `G`
on a complex vector space `V k : Type`. Consider the distribution characters
`Θ_k = Character.distribution μ (ρ k) (hρ k)`. Then the distinct ones, that is the elements of
the range of `k ↦ Θ_k`, are linearly independent over `ℂ` as functions on the test functions
`SchwartzBruhat G`.

The family may contain equivalent representations; they have the same character and give one
element of the range.

`Langlands.Character.linearIndependent_range_distribution_sum`: the same for two finite families
`ρ₁ k`, `k : K₁`, and `ρ₂ k`, `k : K₂`, of irreducible admissible representations: the distinct
elements of the range of the combined family `Sum.elim Θ¹ Θ²` on `K₁ ⊕ K₂` are linearly
independent.

## Proof

Choose an enumeration `Fin r ≃ range Θ` (`Finite.exists_equiv_fin`) and, for each element `γ`
of the range, an index `k(γ)` with `Θ_{k(γ)} = γ`. The representations `ρ (k(γ))`, bundled as
smooth representations (`SmoothRep.of`), are irreducible and admissible. They are pairwise
inequivalent: equivalent admissible representations have equal characters
(`Character.distribution_eq_of_equiv`), so an equivalence between the representatives of `γ`
and `γ'` gives `γ = γ'`. By `Character.finiteFamilyLinearIndependence` (Bernstein–Zelevinsky
1976, Proposition 2.19, in the Library's form `FiniteFamilyLinearIndependenceStatement`), their
characters are linearly independent as linear functionals. Through the enumeration
(`linearIndependent_equiv`), this is the linear independence of the elements of the range. The
coercion of linear functionals to functions (`LinearMap.ltoFun`) is an injective linear map,
so it preserves linear independence (`LinearIndependent.map'`).

For two families, the combined family on `K₁ ⊕ K₂` (spaces `Sum.elim V₁ V₂`, representations,
admissibility and irreducibility defined by cases) has the characters `Sum.elim Θ¹ Θ²`, and the
first statement applies to it.

## Use

In the isolation of one term of a comparison of trace formulas
(`Langlands.TraceFormula.sum_productLabelFibre_eq_zero` and
`sum_centralProductLabelFibre_eq_zero`, `sum_twoFamilyLabelFibre_eq`), the label of a summand at a place is the character of
its local component, and the functions attached to the labels are the characters themselves.
This lemma supplies the hypothesis of linear independence of those functions.
