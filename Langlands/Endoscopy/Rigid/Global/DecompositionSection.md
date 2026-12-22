# Embedding the decomposition groups

`decomp_injective` verifies the subgroup interpretation of the local
absolute Galois group used for Shapiro induction in Kaletha, *Global
rigid inner forms*, §3.5, p. 37. It applies to every choice of the
embeddings $j:\bar F\to\overline{F_v}$. An element of the kernel fixes
the image of $j$. Every local geometric root of a nonzero polynomial
over $F$ belongs to this image, since the polynomial splits over $\bar F$.

At a finite place, let $x\in\overline{F_v}$. Density of $F$ in $F_v$
allows coefficientwise approximation of the minimal polynomial of $x$
by a monic polynomial over $F$ of the same degree. Use the coefficient
radius in `Langlands.Global.Arithmetic.KrasnerNeighborhood`. The lemma
`exists_root_adjoin_eq_of_coeff_lt` gives a root $z$ of the approximating
polynomial with $F_v(z)=F_v(x)$. The kernel fixes $z$, so it fixes $x$
by induction on field adjunction.

At an infinite place use `closureToComplex_comp_eq`. The action on the
complex realization is either trivial or complex conjugation. The preimage
of $i$ is a root of $X^2+1$ and is therefore fixed. Its imaginary part
rules out conjugation.

By compactness and the Hausdorff property the injection has closed image.
`decompositionSection` applies `ShapiroSection.ofInjective` to obtain a
continuous normalized equivariant retraction at each place.
