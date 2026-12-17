# Inducing an étale torsor by a homomorphism of discrete groups

`Langlands.Ngo.EtaleRightTorsor.inductionStatement` proves
[`InductionStatement`](Induction.md) on the big étale site of any scheme $X$.
For a right $D$-torsor $P$ and a homomorphism $f:D\to E$, it supplies a right
$E$-torsor and an $f$-equivariant map from $P$. It proves the universal property
for **every** such pair. All group sections below are locally constant functions
on the test scheme. This allows infinite groups and disconnected tests.

Ngô, *Le lemme fondamental pour les algèbres de Lie* (2010), Definition 1.8.1
and the next paragraph on p. 17 (`ngo-2010-fundamental-lemma-published`,
SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`),
uses the changes of structure group of $\rho_\kappa$ along $o_G(\kappa)$ and
$o_H(\kappa)$. The general construction here follows directly from the
[étale torsor axioms](../EtaleTwist.md) and the sheaf condition.

## Descent in local frames

For each $T\to X$, `Induction.framed_cover` shows that the arrows $S\to T$
with $P(S)$ nonempty form a covering sieve. Indeed, the pullback of $P$ to
$T$ has an étale cover with frames. A rule on these arrows that is natural in
$S$ and invariant under translation of the frame gives a matching family.
Simple transitivity makes the rule independent of the frame chosen on each
arrow. For values in a sheaf, `descend` glues the family and `ext_on_frames`
checks equality by restriction to this sieve.

## The induced torsor

`Induction.Coordinates P f T` assigns to each $k:S\to T$ and $p\in P(S)$ a
coordinate $x(k,p)\in E(S)$, natural under further restriction and satisfying
$$
x(k,pd)=f(d)^{-1}x(k,p).
$$
For a matching family on a covering sieve $A$ of $T$, `Coordinates.glue_val`
glues the coordinate in a fixed frame $p$ on the pullback sieve $k^*A$.
On $l:U\to S$ in this sieve it reads the coordinate of the member over
$k\circ l$ in the restricted frame $p|_U$. The sheaf of locally constant
functions (`constant_isSheaf`) gives the glued value. Its separatedness
proves naturality, the frame change law and uniqueness. Evaluation on identity
arrows recovers the given family, proving `Coordinates.isSheaf`.

Translation by $e\in E(T)$ multiplies $x(k,p)$ on the right by $k^*e$.
For two systems $x,y$, the expression $x(k,p)^{-1}y(k,p)$ is frame independent
because the two left factors cancel. It descends to the unique $e$ carrying
$x$ to $y$. This also bounds the size of the section type despite the index
of all tests. When a section exists its translates exhaust the type, and the
empty type is small as well. `Coordinates.shrink` transports the presheaf and
its action to the universe required by `EtaleRightTorsor`.

For $p\in P(T)$, `Coordinates.ofFrame` assigns the coordinate $f(d)$ in a
frame $q$ on $S$ where $p|_S=qd$. The unique $d$ is given by `coord`.
These sections supply local nonemptiness for `Induction.induced` and give
`Induction.unit`, the equivariant map $p\mapsto[p,1]$.

## Universal property

Let $a:P\to Q$ be any $f$-equivariant map to an $E$-torsor, $g:E\to F$ a
homomorphism and $b:P\to R$ a $(g\circ f)$-equivariant map to an $F$-torsor.
In a frame $p$, write $q=a(p)e$. The only possible factor sends
$$
a(p)e\longmapsto b(p)g(e).
$$
Replacing $p$ by $pd$ replaces $e$ by $f(d)^{-1}e$. Applying
`ChangeOfGroup.change_frame` to $b$ shows that the new expression has the
same value. Thus `exists_image` descends this rule for each section $q$.
Checking in frames gives naturality and $g$-equivariance of `Induction.factor`.
Taking $e=1$ gives `map_factor`. For uniqueness, `factor_unique` uses
`ChangeOfGroup.existsUnique_translate` in each frame, where equivariance and
the required composite force the displayed formula. Separatedness of $R$
then gives equality on every test.
