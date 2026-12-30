# Two alcoves and the normalizer

For an inherited chart, assume `FacetKPLatticeStatement` and a bound \(N\)
satisfying both `WaldspurgerGood N (ringChar k)` and
`Module.finrank ℤ D.X ≤ N`. For any two regular positions in the chart,
`Inherited.normalizer_cover_of_lattice` writes each rational group element
as \(a h b\) with \(h\) normalizing a chart split torus and \(a,b\) fixing
the respective alcoves pointwise.

Use the valid building assignment with unramified descent provided by
`bruhatTitsCompletionCertificate`. The special base supplies a maximal
apartment. Conjugacy of split tori in `FacetApartmentConjugator` gives an
element \(d\) conjugating the normalizer into the chart normalizer and
taking each cocharacter into the chart apartment. Apply
`Chart.exists_kpLatticeAt_in_apartment` at each chart position to choose
the translating element \(d\) simultaneously. The building has common
apartments, so `Chart.normalizer_cover` gives the desired product.

`Inherited.twoAlcoveBruhat_of_lattice_lift` further assumes an invariant
frame (`t.Invariant e`), a base position (`t.Position v₀`) and
`IwahoriWeylLiftStatement`. Under these hypotheses each normalizer element
lifts some Iwahori–Weyl element. The uniqueness argument in
`Chart.bruhat_of_normalizer` identifies the index independently of the
factorization. `iwahoriBruhat_of_lattice_lift` sets the two regular positions
equal. The argument works without using the extra closure hypothesis in
`IwahoriBruhatStatement`.

## The double quotient

`Chart.alcoveEquiv` gives an explicit equivalence from the Iwahori–Weyl
group to `DoubleCoset.Quotient` under the hypotheses that every motion
lifts and every rational point belongs to a cell, for two regular positions
of a realized transport and a base position. For an inherited chart under
all the hypotheses of `Inherited.twoAlcoveBruhat_of_lattice_lift` above,
the first part of `IwahoriWeylLiftStatement` supplies the lifts and the
existence part of the two-alcove theorem supplies the covering.

Send a motion to the class of a chosen lift. If \(h,h'\) lift the same
motion, \(h^{-1}h'\) fixes every position, so lies in the right alcove
fixer. Thus the cell is exactly the double coset of any such lift
(`Chart.Lifts.mk_eq_iff_mem_alcoveCell`). This proves the formula
`Chart.alcoveEquiv_apply_eq_iff` and gives surjectivity by applying
the covering hypothesis to a representative. Injectivity follows
from `Chart.Lifts.unique_doubleCoset`.
