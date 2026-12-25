# Computing the stabilizer mass

`Langlands.Endoscopy.Tempered.stabilizerFrame` proves
`StabilizerFrameStatement` for the local measure comparison used in
[AGIKMS v3](https://arxiv.org/abs/2410.13504v3), Appendix D.4, pp. 188–189.

Let $x=T.x$ and $H=G_x$. Restrict $e$ to the inverse image under $i$ of
the open neighborhood given by `AdjointSlices.exp_centralizer`. On this
smaller chart we have
$$
 e(z)\in H \iff \rho(e(z))i(x)=i(x)\rho(e(z))
 \iff i(z)i(x)=i(x)i(z) \iff z\in C(B).
$$
The first equivalence uses injectivity of $i$ and the conjugation law at
$x$. The second uses the exponential formula. The last is the hypothesis
on the frame. As $C$ is a linear injection of a finite dimensional space
over a complete field, it embeds $B$ topologically. Thus `restrictFrame`
turns $b\mapsto e(Cb)$ into a chart $f$ from $B$ to $H$. Its inverse on
the target is obtained by applying $C^{-1}$ on the image of $C$ after
applying the inverse of the restricted chart. Continuity on each side
follows from the embeddings of $B$ into $Y$ and $H$ into $G$.

Use the two-sided Haar measure $dh$ provided by `T.compatible` and the
closed unit ball of $B$, a compact open additive subgroup. Apply
`exponentialHaar` with $i\circ C$, $\rho|_H$ and $f$. It gives $c>0$
with $(c\,dh)(f(S))=db(S)$ for compact open $S$ in a fixed neighborhood
$V$ of zero contained in the chart source. As a subset of $H$, $f(S)$
is exactly the inverse image of $e(C(S))$ under inclusion. The coefficient
in `FrameMass` is therefore $r=c^{-1}$.

For a linear automorphism $L$ use $L^{-1}(V)$ as neighborhood and apply
the preceding equality to $L(S)$. The identity
$db(L(S))=|\det L|_F\,db(S)$ follows by applying
`map_linearEquiv_addHaar` to $L^{-1}$. This gives the stated coefficient
for $C\circ L$ with the same compatible stabilizer measure.
