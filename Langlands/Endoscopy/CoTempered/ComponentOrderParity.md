# Order parity on one component selection

In the scalar equation of AGIKMS, Corollary 6.5.2 and §7, an odd Arthur length contributes a central tempered character in the denominator. `ComponentOrderParityStatement` gives an equivalent parity test after the infinitesimal comparison. This is a derived criterion for the component version of a one-block selection.

Fix a `ComponentSelection` on an inducing realization. Write $n$ for the Artin order of the numerator representation minus that of the denominator representation, both formed using the conjugated GL parameter. The predicate `ComponentOrderParity` asks for the following.

* If the block has good type, let $a$ be the ambient character on the first inserted copy at the matched occurrence. In even Arthur length, $n$ is even exactly when $a=1$. In odd Arthur length, for each generator selected by the tempered row, $n$ is even exactly when $a$ equals the selected occurrence's character on that generator.
* For any other block, $n$ is even.

Let $z$ be the ambient character evaluated on the full flip, divided in odd length by the value on the tempered row's selected component. The value of an absent component is one. The test is equivalent to $(-1)^n=z$ without further hypotheses.

Now fix a duality. Assume the inducing key is tempered or has an infinitesimal Aubert row assigned to that duality. Assume also `StarCuspidalTrace` for the same duality, place, standard modules and segment parameters. Then the test is equivalent to extension of the gamma quotient at zero with value $z$, and also to `ComponentScalarEvidence` for the same selection. The criterion leaves the parity computation to the particular row.
