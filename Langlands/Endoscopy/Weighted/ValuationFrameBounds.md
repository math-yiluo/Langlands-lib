# Integral frames over valuation rings of an algebraically closed field

This argument supplies the integral extensions used by `BoundedPowers.of_closed_fibre`. It is designed for the evaluation of powers of an automorphism on a frame bundle.

Let $k$ be finite and $K/k$ algebraic. For any field $L$, any embedding $K\to L$ and any valuation subring $V$ of $L$, `constant_mem` puts the image of $K$ inside $V$. Each nonzero element belongs to a finite subextension and has finite multiplicative order. If its image lies outside $V$, its inverse belongs to $V$, hence so does the original image as a nonnegative power of that inverse.

Write $D=\operatorname{Spec}L$. If $X$ is universally closed over $K$, `extend_point` extends any $x:D\to X$ to $\operatorname{Spec} V$. Indeed, the composite to $\operatorname{Spec} K$ determines an embedding of $K$ in $L$. Restricting its codomain to $V$ gives the base map of the valuative square. The existence part of the valuative criterion suffices.

Suppose now that $L$ is algebraically closed. Given a smooth surjection $p:P\to X$, `valuation_frame` lifts any $V$-point of $X$ to $P$. The valuation ring is Henselian by `LocalGalois.Separable.sepClosed_henselian` and its residue field is algebraically closed by `LocalGalois.residue_isAlgClosed`. Pull back the smooth surjection over the given point, take a point over the residue field by surjectivity and local finite type, and apply `HenselianSections.exists_section_of_smooth_of_surjective` to lift it to a section.

For `BoundedPowers.of_frames` take also a $k$-algebra structure on $L$, a map $b:X\to B$, and an affine morphism $Y\to B$ with fibre $Z$ at $b\circ x$. Let $g_n:P\to Y$ be maps over $B$, and let $z_n:D\to J$ be a sequence on a scheme $J$. `FrameRealization` requires that for each lift $w:D\to P$ of $x$ there is a closed immersion $i:J\to Z$ such that every $i\circ z_n$ projects to the identity on $D$ and to $g_n\circ w$ on $Y$. Only the immersion may depend on the frame.

If a global function on $J$ has values $c^n$ on the $z_n$, then `BoundedPowers k c` follows. For each valuation subring containing $k$, extend $x$ and lift the extension to an integral frame. Take the immersion for the restriction of that frame to $D$. Composing the integral frame with all $g_n$ gives simultaneous extensions of the ambient points over the same base lift. The closed fibre bound now gives a common nonzero denominator for all powers at this valuation.
