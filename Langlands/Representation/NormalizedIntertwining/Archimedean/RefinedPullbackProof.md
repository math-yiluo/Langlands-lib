# Pullback of meromorphic families under block refinement

Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, §I.11, p. 641, replace each block by an induced presentation and compare the induced representations and their intertwining operators. The parameter map repeats the coarse exponents and adds the exponents of the inner inductions.

Given irreducible admissible coarse and refined blocks and a product presentation of each coarse block, the proof inverts the bijective maps of those presentations. Induction in stages applied to the inverses gives bijective maps of Harish-Chandra modules on the source and on the permuted target. In the compact picture their action is independent of the parameters. The refined denominator must be nonzero at some point \(t(s)\) of the affine parameter image. With this hypothesis, the proof pulls the denominator and numerator back along \(t\) and conjugates the numerator by the source and target equivalences.

Suppose the refined family presents the standard intertwining integral for a given additive Haar measure. The denominator identity and linearity extend the numerator commutation to the values of the presentations. A sufficiently deep coarse inversion chamber maps into the refined convergence chamber. Intersecting it with the chamber for the integral comparison preserves regularity and makes the coarse value equal the convergent standard intertwining integral for the same measure.

The theorem `refinedPullbackStatement_proof` proves both conjuncts of `RefinedPullbackStatement` by applying `exists_refinedPullback` with `realCompactFactor` over \(\mathbb R\) and `complexCompactFactor` over \(\mathbb C\). In each case the compact factorization is used for the full group and for the group of each coarse block.
