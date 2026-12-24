# Descent of based root-datum isomorphisms for quasi-split groups

`Langlands.GroupScheme.quasiSplitPinnedRealization` proves
`QuasiSplitPinnedRealizationStatement`. Let $E$ be a separable closure of $k$.
For the given affine groups locally of finite type over $k$, suppose we have
Galois pinning data $d,d'$ with tori $T,T'$ and a based isomorphism $f$ of
geometric root data. Assume that the ordinary Galois action preserves the
first base and that $f$ intertwines the two ordinary actions. The proof
constructs a $k$-isomorphism of groups and a compatible $k$-isomorphism of
tori. On cocharacters over $E$ the latter induces `f.coweightEquiv.symm`.

## Choosing the root vectors

The action on the second base follows from the action on the first by
transport along the bijection of indices of $f$. For each group,
`simpleAction` restricts the ordinary action to permutations of the simple
roots. The weight map of this action is the Galois representation on
characters. Hence the permutation of simple roots and the character action
satisfy the compatibility needed in
`SplitPinning.galoisCompatibleRootPinningOfLocallyOfFiniteType`.
The lemma `exists_compatibleVectors` uses it to replace only the root vectors.
The new vectors satisfy $\sigma v_a = v_{\sigma a}$ for the semilinear
Galois action on the Lie algebra. The root data, their bases and the
inclusions of tori remain unchanged.

## Invariance of the pinned lift

Apply `pinnedIsomorphism` over $E$ to these two pinnings. It gives a unique
pinned lift $i$ of $f$. Write $t$ for its isomorphism of tori. The inverse
of character pullback along $t$ is the weight map of $f$. Its equivariance
implies equivariance of pullback itself. Since the target torus is split
and its characters separate homomorphisms, `galoisHomTransport_eq` gives
invariance of $t$ under conjugation by every $\sigma$.

Let $g$ be the conjugate of $i$ by $\sigma$. Conjugating the square for
the inclusions of tori gives the same square with $g$ and $t$, because
the inclusions are defined over $k$. On Lie algebras the pointwise
conjugation identity yields $dg(\sigma v)=\sigma(di(v))$ by
`targetMapLinear_baseChangeGaloisEquiv_of_descentPoint`. For a simple root
$a$ write $a=\sigma c$. Then

$$
dg(v_a)=\sigma(di(v_c))=\sigma v'_{f(c)}=v'_{f(a)}.
$$

Here the last equality uses equivariance on root indices. Thus $g$ is a
pinned lift with the same torus and index maps. Uniqueness gives $g=i$,
as proved in `exists_fixed_iso`.

## Descent over the ground field

The tori are affine because they split over $E$. Apply `Descent.GaloisHom.iso`
separately to the two invariant isomorphisms. Its recovery theorem identifies
their base changes with $i$ and $t$. Faithfulness of scalar extension along
the field extension detects the square over $k$. The cocharacter formula then
follows from the formula for $t$ supplied by the pinned isomorphism theorem.
