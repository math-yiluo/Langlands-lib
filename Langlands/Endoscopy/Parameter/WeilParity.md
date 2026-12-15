# Quadratic Weil conjugation and invariant pairings

Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §2.2, (2.2.3)–(2.2.5), conjugates the first argument of the invariant form and inserts the lift square in its symmetry equation. `QuadraticWeilLift.weilData` realizes those conventions on the common-closure Weil subgroup. Extending by the identity on the Deligne and Arthur factors gives `lData` and `aData`. Right translation of the lift induces `ConjugationData.changeLift`.

## Gamma comparison

`invariantGamma_sign` gives the invariant pairing formulation of Lemma 1.7.3 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3. It applies to two nonarchimedean GL L-representations of equal dimension admitting nondegenerate invariant forms for the same norm-preserving conjugation. If an invertible matrix intertwines the infinitesimal parameters, the quotient of their normalized modified gamma functions has a holomorphic extension at zero with value $1$ or $-1$. The functions use the same additive character and Haar measure. The conclusion concerns the punctured germ.

`invariantPairing_iff` transposes the form to match the argument order of `ConjugatePairing`, transporting along the linear equivalence with the lifted coordinate space. In the reverse direction the duality isomorphism has trivial kernel and hence gives a nondegenerate form. The comparison uses `parameterGamma_sign` with the normalized system, `wdCorrectionSubquotient` and `gammaSign`.

## The Arthur diagonal

`associatedArtinRep` inserts the norm diagonal into the Arthur factor, using `isL_associatedHom` for validity. The norm is invariant under conjugation, so the original invariant form restricts. Swapping the two special linear factors preserves parity, and both infinitesimal parameters evaluate at the same pair of diagonals. Applying the preceding comparison with the identity matrix proves `swap_normalizedGamma_sign`.

Preservation of the **sign** under the associated map requires an additional argument. `HasParity.pullback` treats a homomorphism $f$ compatible with conjugation. Suppose a fixed element $t$ centralizes the image and satisfies $t^2 f(d')=d$, where $d'$ and $d$ are the respective square elements. The form $B(x,\rho(t)y)$ is nondegenerate because $\rho(t)$ is invertible. Centralization gives invariance, and the square equation gives the original parity after using invariance under $t$. For `associated_hasParity` take $t$ to be the inverse ambient norm diagonal of the lift in the Arthur factor. The diagonal of the lift square is the square of the ambient diagonal. This covers lifts of nontrivial norm.
