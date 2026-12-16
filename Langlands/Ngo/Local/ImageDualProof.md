# Computing the dual of an image

`Langlands.Ngo.Local.imageDual` proves `ImageDualStatement`.
Factor $f$ as the surjection $q:M\to B$ onto its range followed by the
subgroup inclusion $i:B\hookrightarrow N$. Contravariance gives
$D_A(f)=D_A(q)\circ D_A(i)$ by `restrictMap_comp`. The properties of
the two arrows follow from `flat_and_surjective_restrictMap` for $i$
and `isClosedImmersion_restrictMap` for $q$.

For a character trivial on the kernel, `descent_to_range` first factors
it through $M/\ker(f)$ by `QuotientAddGroup.lift`, then transports it
across the first isomorphism theorem. Surjectivity of $q$ gives
uniqueness. Conversely $q$ sends each kernel element to zero.

For an algebraically closed field $K$, `extend_from_range` takes roots
of units in $K$ and uses their nonvanishing to obtain divisibility of
$K^\times$. After passing to additive notation, Baer's criterion in
`Module.Baer.of_divisible` extends the descended character along $i$.
The resulting character of $N$ restricts along $f$ to the original one.
The reverse implication follows by evaluating that restriction at an
element of the kernel.
