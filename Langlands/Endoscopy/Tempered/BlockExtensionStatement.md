# Determining a paired extension on a product Levi

`Langlands.Endoscopy.Tempered.BlockExtensionStatement` states a conditional reduction of the operator comparison to separate character identities. Its model is the defining transfer identity of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.10 p. 30, and the two calculations for Lemma 6.3.1 on pp. 106–107. The proposition is an internal generalization of the product calculation. It does not invoke that lemma for tempered parameters.

Let the factors be second countable, locally compact, Hausdorff, totally disconnected groups with Borel Haar measures. A continuous automorphism of finite order acts separately on these finitely many factors. The fixed classes are represented by pairwise inequivalent external tensor products of irreducible admissible representations. Write $A_a$ for the paired extension, $c_a$ for the total character weight of class $a$, $B_{ai}$ for the proposed extension on slot $i$, and $p_a$ for a nonzero residual pairing. All extensions use the forward convention of `Extension`. The group measure is the product measure.

`Match i f t` is a relation between a test and a complex value. It can mean that some matching test has stable character value $t$. Every factor test must have such a value. Three equations are required for all matches.

* On product tests, the sum of the twisted distributions of $A_a$ with weights $c_a$ equals the product of the matched values.
* In the distinguished residual slot $r$, the sum for $B_{ar}$ with weights $c_a p_a$ equals the residual value.
* In each other slot, the twisted distribution of $B_{ai}$ equals that slot's value for each $a$.

For $c_a\ne 0$ the conclusion is the operator equality $A_a=p_a\bigotimes_i B_{ai}$. A functional whose values on pure tensors are products of functionals fixed by the $B_{ai}$ therefore transforms by $p_a$. This gives preservation when $p_a=1$.

Indeed, `BaseChange.twistedDistribution_external_piTensor` gives the product trace for the proposed operator. Taking the nonresidual values outside the sum leaves the residual equation. `HarmonicAnalysis.SchwartzBruhat.span_piTensor` then gives the spanning tests of `ExtensionDeterminationStatement`. Admissible Schur and `FiniteTensor.isIrreducible_external` supply irreducibility. The functional calculation only needs pure tensors to span.

With one GL factor and one residual factor the residual generator uses a residual character identity and ordinary GL trace. The GL flip uses twisted GL trace with the prescribed normalization and an ordinary residual sum when it fixes the residual group pointwise. The hypotheses also permit a simultaneous residual twist. They leave to the application all matching, degree, normalization, lift and packet assertions, including the passage from §1.10 to the tempered range of §D.2, pp. 181–182. Grouping a permutation orbit into one slot requires its own character identity. Tests on just one component of a disconnected factor do not satisfy the stated availability requirement by themselves.
