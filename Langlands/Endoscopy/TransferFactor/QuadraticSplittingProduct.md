# The splitting product for a quadratic torus

In the splitting invariant of Langlands and Shelstad, *On the definition
of transfer factors*, §2.3, the torus term is a product over positive
roots made negative by the inverse Galois action. Consider the formulation
`splittingTorusPart` in `SplittingInvariant`. Suppose that \(K\) is a
separable closure of a field \(F\) of characteristic zero, \(E/F\) is
quadratic, and \(Z\) is identified over \(F\) with the norm-one torus of
\(E\). Fix an embedding \(\tau:E\to K\) over \(F\) and an isomorphism
\(e\) from the pinned torus to \(Z_K\).

Choose a positive root \(\alpha_j\) of the pinning and write
\(\beta_j=\alpha_j\circ e^{-1}\). `transportedCorootPoint` evaluates
\(e\circ\alpha_j^\vee\) in \(Z(K)\). For any assignment of units \(a\),
`splittingTorusPart_quadratic` proves the formula
\[
  \begin{cases}
    1 & \text{if }\sigma^{-1}\tau=\tau,\\
    (e\circ\alpha_j^\vee)(a_{\beta_j}) & \text{otherwise}.
  \end{cases}
\]
Only the unit at \(\beta_j\) enters this calculation. The equivariance
and sign laws for \(a\)-data are separate from this product identity.

The character coordinate from `QuadraticCharacter` identifies the pinned
character lattice with \(\mathbb Z\). Two roots are therefore dependent,
so reducedness makes them equal or opposite. Opposite roots have opposite
signs, giving `eq_of_isPos_rankOne`. This reduces the inversion set to the
empty set or the singleton \(j\), according as \(\sigma^{-1}\) fixes
\(\beta_j\) or moves it. `quadratic_character_action_of_iso` gives the sign
of the action, and the transported root differs from its negative because
the original root does.
