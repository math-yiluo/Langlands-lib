# Coroot factor of the unramified position defect

This calculation specializes the Galois defect from `SingleRootDefect`
to the coordinates of `UnramifiedRootOpposite`. It is used for the
exceptional pair in Halleck-Dubé, Lemma 16.21, pp. 159–160.

Write $L$ for the inertia fixed field and $\Omega$ for the separable
closure. A point of the Levi over $L$ that lies in the pinned torus over
$\Omega$ already lies in that torus over $L$. Indeed, the geometric
inclusion is a monomorphism. The torus preimage is therefore fixed by
inertia and descends. Applying this to the diagonal $d(s)$ of the binary
map gives `unramifiedDiag_torus`. Comparison of rational and coefficient
points identifies its geometric image with the image of `cartanCoroot`
at the same scalar. The resulting `unramifiedCoroot` is multiplicative,
and $d(s)$ is integral if $s$ has valuation zero.

For `PairPositions` assume that all the toral coordinates of $Z$ lie in
$L$. Write $a$ for the chosen positive root and $s$ for its value.
`rootUnit` realizes $s$ in $L^\times$ using its equality up to sign with
the exceptional value. The name refers to invertibility in the field.
Define

$$
f_\sigma=\begin{cases}
1&\sigma s=s,\\
d(s)&\sigma s\ne s.
\end{cases}
$$

`positionFactor_spec` identifies this torus element with the geometric
exceptional factor for any lift of $\sigma$ to $\Omega$. Thus
`normalPart_mem` gives
$f_\sigma^{-1}g\sigma(g)^{-1}\in K_L$, where $g$ is the pinned
diagonalizer and $K_L$ consists of integral points of the Levi model.
The proof lifts the automorphism, uses the geometric defect property
and reflects integrality back to $L$.
