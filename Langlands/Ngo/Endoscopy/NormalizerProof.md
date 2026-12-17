# The normalizer quotient for the complex dual torus

`Langlands.Ngo.dualNormalizer` proves `DualNormalizerStatement` from
[Normalizer](Normalizer.md). Write $X,Y$ for the character and cocharacter
lattices of the input datum $D$, $W$ for its Weyl group and $A$ for its group
of based automorphisms. For the pinned complex dual group $\widehat G$ and
$\widehat T=\operatorname{Hom}(Y,\mathbb C^\times)$, `DualNormalizer.quotient`
is a surjective homomorphism

$$
q:N_{\widehat G(\mathbb C)\rtimes A}(\widehat T)\longrightarrow W\rtimes A.
$$

`DualNormalizer.quotient_spec` identifies its kernel with the embedded torus,
proves that it preserves projection to $A$, and identifies conjugation by each
normalizing element with the action of its image on all of $\widehat T$.

## The connected factor

`dualTorusSections` identifies the image of `dualSection` with the rational
image of the torus inclusion. The pinning supplies a split maximal torus of a
connected reductive group. Since $\mathbb C$ is infinite,
`normalizerPointsInfiniteField` identifies the abstract normalizer and
centralizer of this image with `normalizerPoints` and `centralizerPoints`.
Using `torusCentralizer_carrier_base` and `maximalTorusCentralizer`, the latter
subgroup is exactly the torus image.

`weylGroup` identifies the image of the normalizer on characters with the
weight representation of the Weyl group of the pinned root datum. To reach
that datum from $D$, `transport` first applies `flipWeyl` and then transports
by the inverse of the Weyl group equivalence induced by `splitDatumEquiv`.
For $w\in W$, let $B_w$ be its contravariant coweight map on $Y$.
`transport_char` shows that the resulting weight action sends the character
of $y$ to the character of $B_w^{-1}y$.

The normalizer action on characters uses pullback by the **inverse** torus
automorphism. Characters determine morphisms to the split torus, so the
automorphism itself is `torusAut` of $B_w$. Evaluating the normalizing square
on sections and using `dualTorusSections_precomp` gives the point action
$t\mapsto t\circ B_w$. In `connected_actions`, the image equality and the
transport equivalence give both directions. Each normalizing point acts by
some $w$, and every $w$ has a representative inducing this action.

## The extension and uniqueness

For $n=(g,a)$, `dualPointAction_section` shows that conjugation on the
embedded torus first applies $a$ and then conjugates by $g$. In particular
$(1,a)$ normalizes the torus. Removing this factor from a normalizing $n$
shows that $g$ normalizes the torus in the connected group. Take the Weyl
element $w$ supplied by `connected_actions` and pair it with $a$. Conversely,
for any $(w,a)$ take a representative $g$ of $w$ and pair it with $a$.
The resulting action is bijective on the torus, so $(g,a)$ normalizes it.

To prove uniqueness, `action_faithful` tests the action on all torus points
$y\mapsto z^{\langle x,y\rangle}$ with $x\in X$ and $z\in\mathbb C^\times$.
Two actions agreeing on these points have equal exponents, since the only
integer killing every complex unit is zero. Perfection of the pairing gives
equality of the coweight maps, which determine the automorphisms of $D$.
Thus the torus action determines $wa$ and the outer projection determines
$a$, so cancellation determines $w$.

`Represents` records the outer projection and the conjugation formula.
Composition of conjugations preserves this relation under multiplication.
The identity of $W\rtimes A$ corresponds precisely to elements with trivial
outer factor that centralize the torus, hence to the embedded torus itself.
Uniqueness therefore turns the choice of a corresponding element into the
homomorphism $q$, and the representative construction gives surjectivity.

## Relation to endoscopy

Ngô, *Fibration de Hitchin et endoscopie*, p. 46, immediately before Lemma 10.1
(`ngo-2006-hitchin-endoscopie-v4`, SHA-256
`68b4e4b2514320310a851e135ef65076ef255e00076563e86bd3d4c59fdb0bce`),
describes the normalizer quotient in the centralizer of a finite-order point
with the geometric monodromy group acting. The full pinned action appears in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.8 and Lemma 1.9.1,
pp. 17–19 (`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
Here the quotient uses the entire group $A$ before taking any stabilizer.
For every torus point the centralizer comparison then follows by applying
`IsDualWeylQuotient.image_centralizer` to `quotient_spec`.
