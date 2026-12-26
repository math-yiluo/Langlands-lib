# Removing singularities on finite spans

This is a one-variable analytic lemma for specialization in the compact picture of AGIKMS v3, Theorem 1.8.1 and §§2.1–2.3. The finite expansion and separation arguments here are derived for the smooth algebraic models. They require no norm on the space of smooth vectors.

`CompactTesting.Regular` means that near zero the vector is a finite sum of constant vectors times scalar coefficients analytic at zero. `Separates W f` asks that every nonzero vector in \(W\) be detected by some algebraic functional \(\ell\) for which \(\ell(f(z))\) is meromorphic at zero and has bounded norm along a set accumulating at zero through nonzero parameters. The functional, bound and set may vary with the vector.

`removable_scalar` uses the order of a meromorphic germ. Negative order forces the norm to tend to infinity on the punctured neighborhood, contradicting the bound. Nonnegative order gives an analytic representative.

In `Separates.extend`, assume \(W\) is finite dimensional and \(f(z)\in W\) for all sufficiently small nonzero \(z\). Project to \(W\) using a linear retraction of the inclusion. The linear forms on \(W\) admitting analytic representatives on this projected germ form a subspace of the dual. The scalar result and separation make its annihilator zero. Finite dimensionality makes it the entire dual. Choose representatives for the coordinates of a basis and reconstruct the vector. The finitely many agreements hold simultaneously on a punctured neighborhood. Use the reconstructed vector at zero and keep the original values everywhere else.

`extend_linear` applies this to each input of a family of linear maps. The finite span can depend on the input. Applying any dual functional to a regular expansion gives an analytic scalar function. Uniqueness of limits and separation by the algebraic dual therefore carry the linearity equations through zero. For `intertwines_zero`, a varying input with a regular expansion gives analytic tests after a varying operator that is regular on constant inputs. This proves equivariance at zero when the two group actions are regular on constant inputs and equivariance holds off zero.

The results supply a criterion. They do not assert boundedness, meromorphy or regular variation of the actions for any particular inducing datum.
