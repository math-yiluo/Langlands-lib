# The geometric root condition in an affine chart

`Langlands.Ngo.Cameral.FixedChart.mem_rootFamilies_iff_rootPoints` identifies
the two forms of the root test used in the twisted version of Ngô’s Lemma 2.4.6.
For any affine test $T$, a section $s$ of the auxiliary torsor and a parameter
$c$ in the twisted quotient, `equiv` carries a family into `rootPoints` exactly
when it belongs to `rootFamilies`. The test algebra is $\Gamma(T,\mathcal O_T)$
with its structure map determined by $c$ and the image of $s$ in the twisting
torsor. No reducedness of $T$ is required.

The geometric test comes from Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS **111** (2010), Definition 2.4.5 on p. 35 and Lemma 2.4.6 on p. 36.
Both Lean subgroups require root value one. The comparison of this condition
with excluding $-1$ in good characteristic is `Cameral.mem_rootPoints_iff`.
The chart comparison itself needs no characteristic assumption.

By `mem_rootFamilies_iff_frame` it suffices to use the pullbacks of $s$, allowing
all lifts of $c$. For an algebraically closed field $L$, `fieldPoint` composes
a map into $\Gamma(\operatorname{Spec} L,\mathcal O)$ with the canonical
isomorphism to $L$. Every ring map from the cameral tensor product into $L$
is obtained in this way from `joint` for some geometric lift in the chosen
section, by `existsFrame` and the inverse isomorphism.

`joint_weyl` turns translation of the lift into precomposition on the tensor
product. Injectivity of `joint` for a fixed section and test map then gives
`joint_fixed`, the equivalence of the two reflection conditions. Applying
`equiv_spec` to the root character and using the same isomorphism of global
sections gives `joint_value`. These two comparisons transport the root test
in both directions.
