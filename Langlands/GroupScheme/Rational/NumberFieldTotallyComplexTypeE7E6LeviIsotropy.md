# Isotropy of a full-dimensional descent of the E₆ derived Levi

`NumberFieldTotallyComplexTypeE7E6LeviIsotropyStatement` concerns a semisimple
group over a totally complex number field whose Lie dimension is at least 78.
It assumes that over a cubic Galois field extension the group has a closed
embedding into a simply connected group of dimension 78 with an actual split
pinning of type E₆. Under trialitarian D₄ isotropy, the original group is
isotropic.

This is the E₆ case of the lower-rank argument used for E₇ in Platonov and
Rapinchuk, *Algebraic Groups and Number Theory* (1994), §6.8, printed p. 382,
following the parabolic orbit construction of Lemma 6.32, printed pp. 380–381.
The proof uses the cubic E₆ isotropy reduction to trialitarian D₄, a
specialization of the lower-rank isotropy argument in Theorem 6.26, printed
pp. 352–356. The registered source is
`platonov-rapinchuk-1994-algebraic-groups-number-theory`
(SHA-256 `c333b953ca0ace6306663f648cd853a75da55023bf873e0ef2688d997216717f`).

`numberFieldTotallyComplexTypeE7E6LeviIsotropy` compares the Lie dimensions
using scalar extension and the injective differential of the closed
embedding. Both groups over the cubic field are smooth and connected. The
closed embedding of equal Lie dimension is an isomorphism by
`Lie.isIso_of_mono_of_dimension_eq`. The proof pulls the split maximal torus
and its root datum back along this isomorphism and reflects simple
connectedness down to the number field. Over a separable closure a Weyl
correction identifies the resulting absolute Cartan numbering with the one
in an actual Tits index. The cubically split E₆ isotropy theorem then applies.
