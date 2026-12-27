# Whittaker transport for the ordered tempered Levi

`TemperedTransportStatement` relates the pairing convention in AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, §1.10, pp. 29–31, to the Whittaker
normalization of Theorem 1.8.1(1), p. 27. Appendix D.2, pp. 181–182,
uses both this normalization and the inducing comparison of Lemma 6.3.1,
pp. 106–107. The statement concerns a `TablePlace` with proper self-dual
block presentation and the word and component representative at that
place.

Use an ordered realization with the defining matching normalization,
ordered orbital comparison, image and lifting, tempered GL coordinates
for the irreducible sources, and the smaller tempered packet hypotheses
of `TemperedExtensionStatement`. In addition require a residual occurrence
at the split zero endpoint. Elsewhere require residual selection for the
specified datum and uniqueness of the Whittaker line on irreducible
connected subrepresentations. In the exterior residual case also assume
`DetectsOuterGeneric`. Thus the assertion is conditional on geometric,
analytic and residual packet inputs.

Write $w$ for the Weyl element, $s$ for the residual representative and
$\epsilon$ for its prescribed shift. A normalized family $T$ exists.
For every such family, every inducing class $c$ represented by $k$ and
every inducing functional $\omega$ for the product character,

$$
 \omega((T_{\rm signed}(w)\otimes\pi_c(\epsilon))v)
 = \langle s,k\rangle\,\omega(v).
$$

The shifted paired extension fixes $\omega$. The sign need not be
removed from the formula for the tensor alone. In particular there is
no assumption that all residual labels are trivial.

Each normalized family can be used in a `SignedSource` with the same
automorphisms, shift, Levi factors and product Whittaker data. With
`OrdinaryCharts` this gives an ordinary or common cell comparison and
`TablePlace.GenericActions`. The latter includes `FixesGeneric` for
arbitrary families of the full inducing classes and every connected
family with the stated finite selection and matching Whittaker datum.
It asserts pointwise identity on the generic summands of each supplied
splitting. It does not assert existence of the charts, of the selection,
or of a unique generic summand without further hypotheses.
