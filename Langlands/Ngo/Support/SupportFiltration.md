# Descending induction on supports

`SupportFiltrationStatement` isolates the induction in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §§7.6.3–7.7, printed pp. 126–132.
It gives the free action used for the width bound, conditional on fibre
freeness, a compatible filtration and specialization for larger supports.

Let `C` be a complex on the geometric base. Choose a finite family
`I` of subsets ordered by inclusion. For each `i` choose a point
`x i` on it and perverse summands `B i n` of the perverse degrees of
`C`. Each nonzero summand must have a simple subquotient of support
exactly `i`. Put `A i = Λ(V i)` for a generator space of dimension
`2(d−δ i)`. In the intended application `z i` is the dimension of the
support and `δ i` is its minimum defect. The induction itself takes
these numbers as parameters.

The modules used in the statement have fixed underlying spaces.

* `H i` sums the ordinary cohomology stalks of `C` at `x i`.
  It is finite dimensional and assumed free over `A i`.
* `M i` sums the stalks of `B i n` at `x i` in ordinary degree `−z i`
  over all perverse indices `n`. This row is nonzero. The generators
  of `A i` lower its perverse index by one.
* For a strict superset `t`, `R i t m` sums the stalks of `B t n`
  at `x i` in ordinary degree `m`. The specialization hypothesis is
  the step of Proposition 7.7.4. If `M t` is free over `A t`, every
  `R i t m` is free over `A i`.

`SupportLayers` specifies a finite increasing filtration of `H i`
by `A i`-submodules. Writing `L j = F^(1−j)` for the decreasing
filtration in §7.6 gives layer `L(j+1)/L(j)` in row `−j`. Away
from `j = z i` this layer is the direct sum of `R i t (−j)` over
strict supersets. At `j = z i` it suffices that `M i` be a retract
of the layer. All comparisons are linear for `A i`.

Then every `M i` is free for its specified action. The same row and
its perverse grading witness `FreeSupportAction`. Construction of the
filtration from the perverse spectral sequence and the geometric
comparison across supports are separate inputs.
