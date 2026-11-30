# Solutions of birational group laws over a discrete valuation ring

The theorem `Langlands.AlgebraicGeometry.birationalGroupLawSolution` proves the
proposition `Langlands.AlgebraicGeometry.BirationalGroupLawSolutionStatement`.
Let `R` be a discrete valuation ring and `f : X ⟶ Spec R` smooth, separated,
of finite type and surjective. Every birational group law `m` on `f` has a
solution. If the law is defined on the whole generic fibre of `X ×_R X` and
both universal translations map onto it there, a solution exists with domain
all of `X`.

## Proof

The proof combines four theorems of the Library.

1. `strictBirationalGroupLawRestriction` gives an open `X'` of `X` with
   `FibreGenerizationDense f X'` and `m.IsStrictOn X'`. The first property says
   that every point of `X` has a generization in `X'` lying in the same fibre,
   so `X'` is dense in each fibre of `f`. The second says that the law restricts
   to a strict birational group law on `X'`.
2. `strictBirationalGroupLawHenselianSolution` proves
   `StrictBirationalGroupLawHenselianSolutionStatement`: over a strictly
   henselian discrete valuation ring, a law that is strict on a fibrewise dense
   open, in the sense of `FibreGenerizationDense`, has a solution whose domain
   is that open. Density is a hypothesis of the statement, as the domain of a
   solution is fibrewise dense by definition. Its proof glues translates of the
   strict domain.
3. `strictBirationalGroupLawSolutionDescent` proves
   `StrictBirationalGroupLawSolutionDescentStatement`: if the assertion of
   step 2 holds over every strictly henselian discrete valuation ring, then it
   holds over every discrete valuation ring, with the same two hypotheses on
   the open. Applied to the theorem of step 2, to `X'` and to the density and
   strictness of step 1, it gives a solution `σ : m.Solution` with
   `σ.domain = X'`. The equation of domains is not used further, and `⟨σ⟩`
   proves the first conjunct, `Nonempty m.Solution`.
4. For the second conjunct, `birationalGroupLawGenericGroupSolution` takes the
   same law, the hypothesis on the generic fibre and the witness `⟨σ⟩` of
   existence, and gives a solution with domain `⊤`.

The Lean proof introduces the data, obtains `X'` with its density and strictness
from step 1, obtains `σ` from step 3 applied to step 2 and to these two
properties, and closes both conjuncts with `σ` and step 4.

## Source

Bosch, Lütkebohmert and Raynaud, *Néron Models*, Springer, 1990
(`bosch-lutkebohmert-raynaud-1990-neron-models`). Printed page `p` is PDF page
`p + 7`.

- §5.1, Theorem 5 and its proof, printed p. 114, give the existence and
  full-domain assertions. Definition 2, printed p. 113, specifies a solution.
- §5.2, Proposition 2, printed pp. 115–117, gives strict restriction. Theorem 3,
  printed p. 117, gives existence over a strictly henselian base by the
  construction of §5.3, printed pp. 119–128.
- §6.5, Theorem 1 and Corollary 2, printed pp. 157–158, give the descent step.
- §4.4, Theorem 1, printed p. 109, is Weil's extension theorem, which the proof
  of §5.1, Theorem 5 uses for the full-domain assertion.
