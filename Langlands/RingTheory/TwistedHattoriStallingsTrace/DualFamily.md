# Finite dual families: constructions

The module `Langlands.RingTheory.TwistedHattoriStallingsTrace.DualFamily`
collects constructions of finite dual families, the data from which the
twisted Hattori–Stallings trace `Langlands.twistedTrace` (module
`Langlands.RingTheory.TwistedHattoriStallingsTrace`) is computed.

## Setting

`B` is a ring (`Ring B`: associative and unital, not necessarily
commutative); modules are left `B`-modules. A finite family `x_i ∈ P`,
`f_i : P →ₗ[B] B`, indexed by a finite type, is a *dual family* of `P` when
`Σ_i f_i(y) • x_i = y` for every `y ∈ P`. The results below take this
condition as an explicit hypothesis `∀ y, ∑ i, f i y • x i = y` (the field
`sum_coord_smul` of the structure `Langlands.FiniteDualFamily`, for a family
indexed by `Fin card`). No commutativity and no base field are assumed.

## Results

- `finite_of_dualFamily`: a module with a finite dual family is finitely
  generated (`Module.Finite B P`). The `x_i` span `P`, since every `y` is
  `Σ_i f_i(y) • x_i`.
- `projective_of_dualFamily`: a module with a finite dual family is
  projective (`Module.Projective B P`). By Mathlib's criterion
  `Module.projective_def'` it suffices to give a linear section of
  `Finsupp.linearCombination B id : (P →₀ B) → P`; the map
  `y ↦ Σ_i f_i(y) • single (x_i) 1` is one. Together with
  `FiniteDualFamily.nonempty` this is the dual basis lemma.
- `basis_dualFamily`: a basis `b` indexed by a finite type, with its
  coordinate forms `b.coord i`, is a dual family (`Module.Basis.sum_repr`).
- `prod_dualFamily`: dual families `(x₁ i, f₁ i)` of `P₁` and `(x₂ j, f₂ j)`
  of `P₂` give the dual family of `P₁ × P₂` indexed by the sum type `I₁ ⊕ I₂`,
  made of the elements `(x₁ i, 0)` with the forms `f₁ i ∘ fst` and of the
  elements `(0, x₂ j)` with the forms `f₂ j ∘ snd`. The proof splits the sum
  over `I₁ ⊕ I₂` (`Fintype.sum_sum_type`) and compares components.
- `mul_eq_self_of_mem_span_singleton`: for an idempotent `p` and `y` in the
  left ideal `B p = Submodule.span B {p}`, `y * p = y` (write `y = a * p`).
- `span_singleton_dualFamily`: for an idempotent `p`, the one-element family
  (indexed by `Unit`) made of `p ∈ B p` and the inclusion
  `(Submodule.span B {p}).subtype : B p → B` is a dual family of `B p`:
  `y • p = y * p = y` for `y ∈ B p`.

## Sources

The dual basis lemma and the computation of traces with a dual family
(`x = Σ_i f_i(x) x_i`) are the standard tools of the Hattori–Stallings trace:
A. Hattori, *Rank element of a projective module*, Nagoya Math. J. 25 (1965),
113–120; J. Stallings, *Centerless groups — an algebraic formulation of
Gottlieb's theorem*, Topology 4 (1965), 129–134; H. Bass, *Euler
characteristics and characters of discrete groups*, Invent. Math. 35 (1976),
155–196, in its sections on traces of endomorphisms of finitely generated
projective modules. These papers are cited without page numbers; the proofs in
the module are complete and elementary.
