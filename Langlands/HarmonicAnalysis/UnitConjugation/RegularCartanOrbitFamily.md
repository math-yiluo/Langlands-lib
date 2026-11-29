# Regular orbits on a fixed Cartan quotient

Throughout, `A` is a finite-dimensional semisimple algebra over a field `F` of
characteristic zero, `C_A(x)` is the associative centralizer of `x ∈ A`, and an
element is regular when it lies in `regularSet F A`, the nonvanishing locus of
Harish-Chandra's coefficient `η`. The results below use both hypotheses on `A`
through `regularCentralizerStructure`.

## Constancy of the centralizer

`regularCentralizer_eq_of_mem_cartan`: suppose `C_A(x)` is commutative. Then every
`y ∈ C_A(x)` that is regular in `A` satisfies `C_A(y) = C_A(x)`. Commutativity of
`C_A(x)` gives `C_A(x) ⊆ C_A(y)`. Conversely, `regularCentralizerStructure` shows that
the centralizer of the regular element `y` is spanned over `F` by the products of
central elements of `A` with powers of `y`, and all of these belong to `C_A(x)`.

`regularStabilizer_eq_of_mem_cartan`: for a ring topology on `A`, it follows that the
stabilizers of `y` and of `x` under conjugation by `Aˣ` are the same subgroup.

## Convergence

For the convergence statements `F` is in addition a topological division ring with
closed points, and `A` is a topological ring carrying the module topology over `F`.

`integrable_comp_orbitPoint_of_isClosed_orbit`: let `y ∈ A` have closed conjugation
orbit, let `H ≤ Aˣ` be equal to the stabilizer of `y`, let `ν` be a measure on the
Borel quotient `H \ Aˣ` that is finite on compact sets, and let `p` be a map on this
quotient with `p(Hg) = g⁻¹ y g`. Then `f ∘ p` is `ν`-integrable for every
Schwartz–Bruhat function `f` on `A`. This is `orbitalIntegralConverges_of_isClosed_orbit`
written for an equal stabilizer subgroup; it uses neither semisimplicity nor
characteristic zero.

`integrable_cartanOrbitalPoint`: assume moreover that `A` is Hausdorff. Let `x` be
regular in `A` with commutative centralizer, let `ν` be a measure on the Borel
quotient of `Aˣ` by the stabilizer of `x` that is finite on compact sets, and let
`y ∈ C_A(x)` be regular in `A`. Then for every Schwartz–Bruhat function `f` on `A` the
function `q ↦ f (cartanOrbitalPoint F x hC (q, y))`, whose value at the coset of `g`
is `f (g⁻¹ y g)`, is `ν`-integrable. No compatibility of `ν` with Haar measures is
assumed. In the proof, `regularCentralizerStructure` shows that the centralizer of the
regular element `x` is reduced, so `y` is annihilated by a separable polynomial and
its orbit is closed by `isClosed_conjugationSaturation_of_separable`. The equality of
stabilizers above presents this orbit on the quotient based at `x`, and the previous
lemma applies.

## Source

The argument is the associative centralizer form of the fixed Cartan orbit maps in
Kottwitz, *Harmonic analysis on reductive p-adic groups and Lie algebras*, Clay
Mathematics Proceedings 4 (2005), §17.1, pp. 459–460, using the closed-orbit
convergence in §13.11, p. 452. The source works with a connected reductive group over
a p-adic field and a maximal torus; the statements here are for the unit group of a
finite-dimensional semisimple algebra and a commutative centralizer of a regular
element.
