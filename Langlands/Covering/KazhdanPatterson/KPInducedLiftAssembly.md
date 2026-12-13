# Combining the character expansions

The lemmas in this module implement the comparison of the two induced characters for the full group in Zou, *Local metaplectic correspondence and applications* (2023), Propositions 3.4 and 3.10(1), pp. 10–11 and 13–14. They take the block compatibility of the corrected star and the character expansion on the cover as hypotheses.

For two roots of the same power, the quotient of their stars lies in the central kernel, so simultaneous conjugation preserves the quotient. Given the star identity on blocks, `ratio_blocks` computes this quotient by projecting the tuple of block quotients through the central product presentation. On coefficients the projection takes the product, giving the factorization after applying the faithful character.

`linear_value` deduces the ordinary character of the external tensor product from the twisted formula with identity operators. It then applies the linear induced character formula and transports the value along an equivalence of representations.

In `of_expansion`, choose a Levi class system for the power and a conjugator for each class. Use `fibreEquiv` to evaluate each root in these same coordinates. The block lifting hypotheses now give the needed block character values on both sides. The assumed cover expansion evaluates the genuine character. The linear expansion evaluates the linear character separately at every root, using `root_classes`. Extend the resulting function by zero off the fibre. Finally, `assemble_sum` applies the block lifting identities, with the discriminant and coefficient factors separated by `weight` and the assumed ratio formula. This proves the full lifting relation under the stated hypotheses.
