# Compatibility of prime-to-\(p\) centralizer transports

`RegularAwayCentralizerTransportStatement` compares two routes from the
centralizer of a regular rational reference to the centralizer of the
away component of a rational lift. One uses the rational transport
to the lift and the ordinary centralizer identification. The other
uses the rational transport to the rational entry of a triple, the
triple's away centralizer isomorphism, and ordinary away conjugation.
The statement assumes division data and that the triple's away
centralizer isomorphism is induced at each retained place by a
geometric conjugator of the corresponding entries. It asserts
pointwise agreement in the ambient away group.

The proof uses the naturality of centralizer inclusion and rational
transport under coefficient maps. Over the algebraic closure of each
away completion, the composite conjugator sends the reference to the
lift. `RegularCentralizerTransport.pointsContinuousEquiv_unit_eq_conj`
identifies its action on the centralizer with that of the geometric
transport. Injectivity of the underlying unit map gives equality
over the closure. Faithfulness of scalar extension descends the
equality to the completion, and the evaluations of a prime-to-\(p\)
finite-adelic tensor jointly distinguish its points.
`regularTriple_awayEquiv_eq_conj` applies this argument to
`RegularTripleOrbitalData.awayEquiv_spec`.

The comparison follows from the regular centralizer identifications
used on the finite adelic quotient and the away orbital integral in
Kottwitz, *Points on some Shimura varieties over finite fields*,
J. Amer. Math. Soc. 5 (1992), §16, pp. 432–433 and (19.2), p. 441.
