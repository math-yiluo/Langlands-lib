# Local closedness of rational twisted orbits

Let $F$ be a nonarchimedean local field of characteristic zero and $G$ a
connected reductive group scheme over $F$, with the affine and local finite
type hypotheses of `RationalClassOpenStatement`. For an automorphism $\theta$
of $G$ and any $p\in G(F)$, `RationalClassLocallyClosedStatement` asserts
that the image of $x\mapsto x^{-1}p\theta(x)$ in $G(F)$ is locally closed
in the local field topology. There is no semisimplicity hypothesis on $p$.

The proof `rationalClassLocallyClosed` adapts the open image argument in
`RationalClassOpen`. Local closedness is useful when applying the open mapping
theorem on individual orbits. Relative openness in a geometric class alone
would still require topological information about that class.

Write $\varphi$ for the pullback on affine coordinates under the orbit map.
Use the affine point homeomorphism to identify $G(F)$ with its algebra points.
The zero locus $Z$ of $\ker\varphi$ is closed by continuity of evaluation.
All rational conjugates of $p$ lie in $Z$ by `affineRationalPointHomeomorph_conj`.
The intersection $Y$ of the preimages of $Z$ under all twisted conjugations
is therefore a closed invariant set containing $p$. The identity conjugation
shows $Y\subseteq Z$.

The source coordinate ring is a domain by smoothness and connectedness,
and is of finite type. By `exists_isOpen_inter_eq_image` there is an open $V$
whose intersection with $Z$ is the image of the rational points where a
certain nonzero regular function does not vanish. By `exists_eval_ne_zero`
there is such a rational point. Thus $V$ meets the rational orbit and every
point of $V\cap Y$ belongs to the orbit. `iUnion_preimage_inter_eq_range`
now identifies the orbit with $Y$ intersected with the open union of the
translated patches. This gives the claimed local closedness.
