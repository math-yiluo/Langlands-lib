# Transferring a maximal torus while constructing an inner form

In *A stable trace formula III*, §7, proof of Lemma 7.2, pp. 100–101,
Arthur constructs a global inner form and then arranges the embedding of a
maximal torus. `TorusAdjointTransferStatement` gives a joint construction
when the prescribed local data are classes in the image torus. The
multiplicity condition is exact for realizing these **torus classes**.
The order of a class can drop upon passage to the adjoint group.

Let $F$ be a number field, $q:G\to A$ an adjoint quotient, and
$i:T\to G$ a maximal torus. There are a maximal torus $d:D\to A$ and a
flat surjective homomorphism $p:T\to D$ locally of finite presentation
with $dp=qi$. Every Galois extension of number fields $E/F$ splitting
$T$ also splits $D$.

Take a finite set $S$ of finite places, each with a unique prolongation
to $E$, a distinguished $u\in S$ with `FullCompletion` data, and
$x\in H^1(F_u,D)$. There is a family $c_v\in H^1(F_v,D)$ at all finite
places, equal to $x$ at $u$, having the same pairing as $x$ on all
globally fixed dual points at each $v\in S$, and trivial off $S$.
For $x=1$ the entire family is trivial.

The order of $x$ divides $|S|$ if and only if `RealizesTorusTransfer`
holds for this family. This means the following.

* A locally constant cocycle $z$ with values in $D(\bar F)$ has these
  finite classes and trivial real classes. The locally constant cocycle
  $a=d(z)$ is its pointwise image. At every finite place the restriction
  of $a$ is the image of a representative of $c_v$. The localizations
  use the standard embeddings of algebraic closures.
* There are a connected reductive group $H/F$ and an isomorphism
  $e:H_{\bar F}\to G_{\bar F}$ realizing the action twisted by $a$ in
  `IsAdjointTwist`. For this $e$ there is exactly one maximal torus
  embedding $j:T\to H$ with $e j_{\bar F}=i_{\bar F}$. If $c=1$ the
  group $H$ itself equals $G$.
* At every finite place where $c_v=1$ and every infinite place,
  `TrivialTwistAt` holds. The restricted cocycle is a coboundary,
  $G$ and $H$ are isomorphic over the completion, and $H$ is quasisplit
  there if $G$ is quasisplit over $F$.

The construction combines the pairing criterion of `TorusTwistCopies`
with descent. Geometric points of $D$ lift to $T$, so their inner action
fixes the original torus pointwise. This version assumes a local torus
class and compares copies by their pairings. Identifying local fields,
lifting a prescribed inner twist, matching specific local embeddings and
transferring a Levi subgroup are separate steps in Lemma 7.2.
