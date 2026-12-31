# Whittaker sources from reflected Levi factors

`Langlands.Endoscopy.Tempered.blockSources` proves
[`BlockSourcesStatement`](BlockSourcesStatement.md). It constructs a single
normalized operator for each general linear label occurring in the presentation.
The input gives a signed action on the Levi group and extensions on the full
inducing spaces. The proof recovers a twisted equivalence on each block from
these extensions, then normalizes it on the block's Whittaker line.

This uses the normalization of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §1.4, pp. 18–19. The paragraph before Lemma 6.3.1 on
p. 106 applies that normalization to the general linear factor of a maximal
Levi. Here the irreducible tempered model serves as its own standard source.
The restriction and contraction below work with several factors. Identifying
the scalar of the original extension on the full inducing space, as in the
comparison of Lemma 6.3.1, is a separate question.

## Restricting a reflection to one axis

Since the presentation has a positive number of blocks, `p.proper ht` gives
both strict bounds. `ProperInduction.smaller` allows us to choose one class
$c$ in the residual support. `ProperInduction.gl_smaller` supplies the degree
inequality needed for the tempered coordinates at every position.

Fix a position $j$. Write $i_j(g)$ for the Levi element with $g$ in slot $j$
and the identity everywhere else, including the residual factor. In `reflected`,
let $a$ be the action of the lift of the reflection `p.reflGen j`, and let $E$
be its extension at residual component zero and class $c$. The permutation is
the identity and only the sign at $j$ changes, so the lift formula gives
$a(i_j(g))=i_j(\theta g)$, where $\theta$ belongs to the label at $j$.
The intertwining equation for $E$ has $\pi_M(a^{-1}(m))$ on the source.
Substituting $m=a(i_j(g))$ gives

$$
E\,\pi_M(i_j(g))=\pi_M(i_j(\theta g))\,E.
$$

## Extracting a nonzero block map

`BlockSources.axisEquiv` writes the inducing space as
$(\bigotimes_i V_i)\otimes W$, with residual space $W$. Irreducibility gives
nontrivial factors. Choose a nonzero pure tensor $v=\bigotimes_i v_i$ and a
nonzero $w\in W$. Injectivity makes $E(v\otimes w)$ nonzero. First choose a
functional $\varphi$ on $W$ whose slice of that image is nonzero. Then choose
a contraction $C$ to $V_j$ that is nonzero on this slice and commutes with
endomorphisms acting in slot $j$.

Let $e_j(x)$ replace $v_j$ by $x$ in $v$. The resulting linear map is

$$
T(x)=C\big((1\otimes\varphi)E(e_j(x)\otimes w)\big).
$$

The choices of both contractions give $T(v_j)\ne 0$. Acting on $e_j(x)$ by
the axis element replaces $x$ by $\pi_j(g)x$. On the output, the residual
slice commutes with the axis action by `slice_action`. The corresponding
identity for $C$ follows on pure tensors from its defining property and
extends by linearity. Thus $T\pi_j(g)=\pi_j(\theta g)T$. Pullback by the
surjective automorphism $\theta$ preserves irreducibility, so the nonzero
intertwiner $T$ is bijective.

## Normalization, descent and uniqueness

The lemma `pins` transports `entrywiseCharacter_upperTwist` through the
matrix coordinates. Invariance of the additive character ensures that the
twist carries each element of the specified subgroup to one with the same
character value. `TemperedGLCoordinates.line` gives $\theta^2=1$ and a
one-dimensional Whittaker space. Choose a nonzero functional $\Omega$ on this
line. Admissible Schur gives the scalar endomorphism property, so
[`whittakerNormalization`](../WhittakerNormalizationProof.md) normalizes the
twisted equivalence to an involution fixing $\Omega$. The identity map is a
standard projection by `isIrreducibleHead_self` and the same scalar property.
The lemma `source` uses this projection and the given subgroup and character.

The choice of source is indexed by a label and a proof that it occurs.
Proof irrelevance makes this a single choice even when several positions have
the same label. [`signedBlockLines`](SignedBlockLines.md) gives a simultaneous
Arthur descent, the dimension of each line, and pointwise preservation of its
functionals by every descent. The equality of group automorphisms in
`Descends` turns the assumed lift formula into `SignedLifts`.

Finally the descended operator satisfies the twisted intertwining equation by
`IsArthurDescent`. It and any competing twisted equivalence fixing the line
both define Whittaker twists at the same nonzero functional. The uniqueness
clause of `whittakerNormalization` identifies both with the same operator.
