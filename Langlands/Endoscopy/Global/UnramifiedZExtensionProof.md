# Choosing one kernel for all unramified places

`Langlands.Endoscopy.Global.unramifiedZExtension` proves the
[global statement](UnramifiedZExtension.md). The main step is the field
result `Langlands.GroupScheme.UnramifiedKernel.exists_zExtension`.
Given a quasi-split connected reductive group $G$ over $k$, it chooses one
z-extension with kernel $Z$ such that for every field extension $L/k$ in
the same universe, $Z_L$ splits whenever $G_L$ has a split maximal torus.
This implements the choice of torus in Arthur's *A stable trace formula I.
General expansions*, §7, proof of Lemma 7.1, p. 90. The field result makes
the dependence on the splitting field explicit.

## The torus in the simply connected cover

Choose a maximal split torus $A$ of $G$ for which $M=Z_G(A)$ is a torus,
using quasi-splitness. Then $M$ is a maximal torus of $G$. For an extension
$L/k$ as above, the centralizer commutes with base change. Since $A_L$ is
split and $G_L$ has a split maximal torus, `exists_split_maximalTorus_of_torusCentralizer`
gives a split maximal torus of $M_L$. Its inclusion is an isomorphism
because $M_L$ is a torus. This proves `split_centralizer`.

Let $p$ be the composite of the simply connected cover $C\to G_{\rm der}$
with the inclusion into $G$. In `exists_induced_preimage`, apply the
[centralizer preimage theorem](../../GroupScheme/SimplyConnected/SplitTorusCentralizerCoverPreimageProof.md)
to $A$, its centralizer $M$, and the identity maximal torus of $M$. It
exhibits $Z=p^{-1}(M)$ as the centralizer of a split subtorus of $C$,
and gives a maximal torus of $Z$ splitting over every extension that
splits $M$. The [maximal torus preimage theorem](../../GroupScheme/SimplyConnected/DerivedCoverMaximalTorusPreimageProof.md)
shows that $Z$ itself is a torus. The two descriptions of the preimage
agree by uniqueness of the group representing a subgroup functor.
Consequently the maximal torus inclusion is an isomorphism, so $Z_L$
splits whenever $G_L$ has a split maximal torus.

In `induced_centralizer`, the [cocenter theorem](../../GroupScheme/Rational/SplitTorusCentralizerCocenterProof.md)
for centralizers of split subtori in simply connected groups gives
inducedness. Indeed, $Z$ is commutative, so we can take the unit subgroup
as its derived subgroup and the identity of $Z$ as the quotient map.

## Embedding the kernel of the central cover

Use the central torus $i\colon R\hookrightarrow G$ of the
[z-extension existence proof](../../GroupScheme/ZExtensionExistenceProof.md).
The multiplication map
$$
m\colon R\times C\longrightarrow G,\qquad (r,c)\longmapsto i(r)p(c)
$$
is surjective because $R$ and $G_{\rm der}$ generate $G$ and the cover
of $G_{\rm der}$ is surjective. The flatness theorem for surjective
subgroup multiplication applies, and the kernel of $m$ is central.

The second projection embeds $\ker m$ into $Z$. Indeed, on every test
scheme a point $(r,c)$ in the kernel satisfies $p(c)=i(r)^{-1}$.
This element is central in $G$, so it centralizes $A$ and $c$ belongs
to $p^{-1}(M)$. If $c=1$, then $i(r)=1$, whence $r=1$ because $i$ is
a closed immersion. Thus the projection is a monomorphism, and so is
its factorization through $Z$ (`kernel_embedding`).

The product $R\times C$ is connected reductive, and each commutator lies
in the copy of $C$ since its $R$-coordinate is trivial. With $C$ simply
connected, the [pushout theorem](../../GroupScheme/ZExtensionPushout.md)
applies along the monomorphism $\ker m\to Z$. The resulting z-extension
has the chosen induced torus $Z$ as its kernel, retaining the splitting
property just proved.

## Specialization to a finite place

Fix the extension over $F$ before choosing a finite place $v$. Take
$K=F_v$ and let $L$ be the fixed field of inertia in the separable
closure of $K$. The splitting clause of unramifiedness of $G_K$ supplies
a split maximal torus of $(G_K)_L$. In `split_tower`, the
[base change isomorphisms](../../GroupScheme/Reductive/StarActionFiniteStageTower.md)
transport this torus to $G_L$ for the composite $F\to K\to L$ and the
resulting splitting of $Z_L$ back to $(Z_K)_L$. The torus $Z_K$ is
[quasi-split](../../Stabilization/TwistedElliptic/RegularPrenormQuasiSplit.md),
and the identity of $(Z_K)_L$ supplies a split maximal torus by
`maximal_id`. These are exactly the two local conditions on the kernel.
