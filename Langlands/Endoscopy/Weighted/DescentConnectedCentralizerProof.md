# The connected centralizer at a descended representative: proof

`descentConnectedCentralizer` proves
[`DescentConnectedCentralizerStatement`](DescentConnectedCentralizer.md). The
statement concerns the point $\phi = g^{-1}\delta g$, written `B.conj g δ`, with
twisted Jordan factors $\xi$ and $u$, while the automorphism $\beta$ and its fixed
group $a : A \to G$ are attached to the original point $\delta$. The proof moves
$\beta$ and $a$ to $\phi$ by an inner automorphism, applies
`jordanCentralizer` (the proof of `JordanCentralizerStatement`) at $\phi$, and
then transports the resulting equality of subgroups of $G(F)$ to the ambient
group $R$.

## Moving the automorphism to the conjugate

For a twisted space, `ad_conj_apply` records
$$\operatorname{ad}(g^{-1}\delta g)(y) = g^{-1}\,\operatorname{ad}(\delta)(g y g^{-1})\,g,$$
derived from `TwistedSpace.ad_left` and `TwistedSpace.right_eq_left_ad`.

`conjAut β g` is the automorphism of $G$ whose underlying morphism is the
composite `(G.innerIso g).hom ≫ β.asIso.hom ≫ (G.innerIso g).inv`, that is
$\operatorname{Int}(g^{-1}) \circ \beta \circ \operatorname{Int}(g)$. By
`rationalPoints_map_innerIso` and `rationalPoints_map_innerIso_inv` it acts on
rational points by $x \mapsto g^{-1}\beta(g x g^{-1})g$
(`rationalPoints_map_conjAut`). With the formula above and the hypothesis on
$\beta$, it therefore realizes $\operatorname{ad}(\phi)$ on $G(F)$.

`isRepresentedBy_fixed_conj` shows, for any automorphism $e$ of $G$ and any
endomorphism $f$, that if $a$ represents the fixed subgroup functor of $f$, then
$a \circ e^{-1}$ represents the fixed subgroup functor of
$e^{-1} \circ f \circ e$. The composite is still a monomorphism. On points over a
test scheme, $x$ is fixed by the conjugated endomorphism exactly when $e(x)$ is
fixed by $f$, that is, when $e(x)$ factors through $a$. Taking
$e = \operatorname{Int}(g)$, the morphism `a ≫ (G.innerIso g).inv` represents the
fixed group of `conjAut β g`. Its source is still the smooth affine group $A$.

## The connected centralizer at the conjugate

`regularToralStabilizer` (the proof of `RegularToralStabilizerStatement`)
applies to the regular toral class of $Y$ in $D$. It gives a maximal torus
$T \to D$ representing the full Lie-element centralizer of $Y$. The torus $T$ is
smooth and connected (`IsTorus.smooth`, `IsTorus.connectedSpace`) and affine, as
a closed subgroup of the affine group $D$ (`IsClosedSubgroup.isAffineHom`).

`jordanCentralizer` is applied with the twisted point $\phi$, its Jordan factors
$\xi$ and $u$, the automorphisms $\alpha$ and `conjAut β g`, the connected fixed
group $k : D \to G$ of $\alpha$, and the logarithm $Y$ of $u$. Its last
assertion, for the presentations `a ≫ (G.innerIso g).inv` and $T$, with $T$
connected, states that the image of $A^0(F)$ under
`identityComponentι A ≫ a ≫ (G.innerIso g).inv` equals
$k(\operatorname{Stab}_{D(F)}(Y))$. By `rationalPoints_map_innerIso_inv` that
image is $g^{-1}\,\operatorname{im}(A^0(F))\,g$, where
$\operatorname{im}(A^0(F))$ is the image under `identityComponentι A ≫ a`. Thus
$$g^{-1}\,\operatorname{im}(A^0(F))\,g = k\bigl(\operatorname{Stab}_{D(F)}(Y)\bigr).$$

`jordanLogarithm` (the proof of `JordanLogarithmStatement`), applied at $\phi$,
identifies the stabilizer: $d \in \operatorname{Stab}_{D(F)}(Y)$ if and only if
$k(d)$ lies in the centralizer of $\phi$ in $G(F)$.

## Transport to the ambient twisted space

Since $e$ is a homomorphism, conjugation by $e(g)^{-1}$ after $e$ equals $e$
after conjugation by $g^{-1}$. Hence the left side of the statement is
$$e\bigl(g^{-1}\,\operatorname{im}(A^0(F))\,g\bigr) = e\bigl(k(\operatorname{Stab}_{D(F)}(Y))\bigr).$$
For $d \in D(F)$ the intertwining hypothesis gives
$E.\mathrm{conj}(e(k(d)))(l(\phi)) = l(B.\mathrm{conj}(k(d))(\phi))$. So if $k(d)$
centralizes $\phi$, then $e(k(d))$ centralizes $l(\phi)$. Conversely, if
$e(k(d))$ centralizes $l(\phi)$, injectivity of $l$ shows that $k(d)$
centralizes $\phi$. Together with the stabilizer criterion this gives
$$e\bigl(k(\operatorname{Stab}_{D(F)}(Y))\bigr) = Z_E(l(\phi)) \cap e(k(D(F))),$$
which is the right side of the statement. Injectivity of $e$ is not needed.
