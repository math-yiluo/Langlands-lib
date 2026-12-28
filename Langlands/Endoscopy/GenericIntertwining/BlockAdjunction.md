# Compact adjunction for reflected block integrals

We start from the Weyl integral of AGIKMS v3 §1.7 (p. 24) for a GL block permutation and for its inverse. Pulling both operators back to a common Levi gives a way to study the normalization problem of Theorem 1.8.1 and §§2.1–2.3. The calculation here derives the unnormalized adjoint pairing directly from measured integrals. For the related adjunction and normalization discussion see Arthur, *The Endoscopic Classification of Representations*, §2.3, pp. 82–83.

For parabolics $P,Q$ with Levi $M$, `IsCompactAdjoint` means that for every pair of sections at the indicated parameters,

$$
\int_K b((Jf)(k),g(k))\,dk=\int_K b(f(k),(J'g)(k))\,dk.
$$

The Hermitian form is antilinear in its first variable. The two parameter vectors are $s$ and $-\bar s$ in the original coordinates. Their unramified characters satisfy $\overline{\chi_s(m)}\chi_{-\bar s}(m)=1$. `PairedIntegrals.compact` uses this identity, the two Iwasawa factorizations and openness of the character kernels in `RadicalExchange.pairing`. The measure on the ambient group is the same on the two sides.

For general linear groups, `product_positive` takes the tensor of the individual invariant forms, including the trivial twists at zero, and restricts it to the embedded Levi. `embedded_unitary` obtains the forms by tempered unitarity for irreducible blocks. The height calculation of `BlockHeight` and the simultaneous integral realizations of `TemperedPairing` now give `Operators.compact_in_chamber` for every parameter in a sufficiently positive chamber. The inverse permutation acts on the permuted blocks. The map `opposite` includes the tensor change of carrier and correction by the signed product of the two representatives.

`Operators.exists_adjoint` also supplies the rational presentations, with nonzero normalized values at zero. The adjunction just proved concerns the **unnormalized** values `direct` and `opposite` in the region of convergence. Extending it and computing the scalar of normalization are separate steps.
