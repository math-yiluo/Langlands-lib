# Small standard degrees in the p-adic induction

This specializes `PadicAssembly` to the packet and intertwining relations
of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets*, arXiv:2410.13504v3, §§1.5–1.6 and 1.10, especially
Hypothesis 1.10.4, Theorem 1.10.5 and Corollary 1.10.7. The explicit
examples and the restriction of the unitarity input to a single parameter
are deductions in the local system formalism.

The applications assume `PadicCoPrinciples`, `PadicStagesStatement`,
`OrdinaryInductionTraceStatement` and `PadicRowsThrough` at the indicated
bound. These include comparison and realization inputs. The results do
not construct these data. The convention for the trivial orthogonal
endpoint follows from the generator hypotheses at degree zero by applying
the early steps with the vacuous smaller-degree hypothesis.

## Degrees one and two

By `Index.small_parameters` both special linear factors act trivially in
degrees zero and one. In the first case there are no matrix entries and
in the second case `Index.trivial_on_line` applies. Thus the global case
requiring a non-tempered parameter is empty below either bound. In
`PadicPrior.of_small` only the final spectral assertion at smaller degrees
has to be supplied to build the prior input.

* At bound one `PadicCoPrinciples.unitaryLine` gives `LineRelations` for
  **every** parameter of the norm-one torus, including
  `Index.trivialUnitaryLine`. In fact `PadicAt.line` works at every key of
  degree one. The component index is one, so the component criterion gives
  ordinary temperedness. Positivity follows from temperedness of the
  parameter and the scalar assertion follows from co-temperedness. Pairing
  bijectivity and `PacketTable.one_character` give a unique occurrence with
  trivial pairing. Its character evaluates the principal transfer, every
  supported matching product, and the intertwining trace for every
  presentation and word.
* At bound two `PadicCoPrinciples.planes` gives the row formula for the
  Deligne plane of split $\mathrm{SO}_3$, unitarity of its members and the
  row formula with factor two for every split $\mathrm O_2$ parameter.
  For the Arthur plane it uses the co-tempered step, `arthurShape` and
  `arthurTrace` to give the factor degrees and the point character and
  intertwining identities, including multiplicity one and scalar action.

## Unitarity at a single key

`EarlierAt` asks for the earlier comparison and discrete realization in
row coordinates at just this key if it belongs to `GlobalCase`.
`PadicAt.unitaryAt` applies positivity outside that range. Inside it, the
second row character identity gives extraction by `Fibre.extract` and
`Fibre.unitary_members` applies to the given discrete realization. This
gives the conditional unitarity assertion for the Arthur plane above.

At any bound at least four, `PadicCoPrinciples.mixed` applies the bounded
induction with `PadicPrior` below the bound. The mixed plane on split
$\mathrm{SO}_5$ lies in neither pure range. The proof obtains all local
relations in both normalizations and the implication from `EarlierAt` to
unitarity. Taking the bound equal to four avoids using a final spectral
comparison at the degree of this example.
