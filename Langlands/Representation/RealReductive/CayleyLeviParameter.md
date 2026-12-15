# Restriction of Harish-Chandra parameters to the norm-one Levi

Use the common tangent coordinates of `CayleyLeviRoots`. The map
`wallLeviTangent` embeds the compact Levi Cartan $\mathfrak b$ into the
inverse Cayley Cartan $\mathfrak t$. On the ambient associative algebra
it is the inclusion. Consequently it respects exponentials. Since every
element of the compact Levi Cartan subgroup is an exponential,
`wallLeviTorus` takes that subgroup into the compact Cartan subgroup for
$\mathfrak t$. Composing characters with this homomorphism proves that
`wallLeviForm` preserves analytic integrality.

For $\gamma$ vanishing on the compact normal $N$, the coroot vector of
the restricted form maps to the ambient coroot vector. Indeed the trace
pairing is unchanged on the common tangent, and the image is orthogonal
to $N$. The defining duality for the imaginary part of $\gamma$ thus
holds on both summands of $\mathfrak t$. Uniqueness gives
`corootVector_wallLeviForm`. The resulting equality of root pairings
implies dominance on `wallLeviPositiveRoots` when the ambient parameter
is dominant for the original system with distinguished compact coroot
generator $N$. By the root bijection, the restriction is regular precisely
when the ambient parameter pairs nontrivially with all roots vanishing on
$N$.

For the Harish-Chandra parameter assertion assume inner type, a pair of
positive systems $S\cup\{\beta\}$ and $S\cup\{-\beta\}$ with
$\pm\beta\notin S$, and compact coroot generator of $\beta$ equal to
$N$. Let $L$ denote `wallLeviForm` and $V$ the induced Levi positive
system. The residual weight from `CompactResidualWeight` restricts to
$L\lambda-\rho_V$ because the common tangent lies in the kernel of
$\beta$ and `wallLeviForm_rho` transports the orthogonal half-sum.
For a Harish-Chandra parameter $\lambda$ dominant for the first system,
that residual weight is analytically integral. Restrict its character
and use dominance to obtain `isHarishChandraParameter_wallLeviForm`.
