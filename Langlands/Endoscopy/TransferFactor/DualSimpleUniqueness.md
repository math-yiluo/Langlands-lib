# Uniqueness of a dual simple Tits representative

The simple Tits representative in Langlands–Shelstad, *On the Definition of
Transfer Factors*, §2.1, is a product of three root elements. In the matrix
formulation `IsDualSimpleTitsElement` the negative root homomorphism is an
abstract group homomorphism with the prescribed torus action. The following
argument derives uniqueness of the representative from those axioms, without
assuming algebraicity of that homomorphism or an ambient rank-one model.

`IsDualSimpleTitsElement.unique_of_centralizer` assumes that the torus is
self-centralizing in the identity part of the matrix group and that the
positive root homomorphism satisfies `IsDualRootHom`. For a simple index of
an `IsDualSplitting`, these assumptions are automatic
(`IsDualSimpleTitsElement.unique`).

## Comparison in the group

Write $U$ for the image of the positive root map and $X=x_i(1)$. Let the
two representatives be $m=XYX$ and $m'=XZX$ with $Y,Z$ the respective
negative root elements at $-1$. Since the representatives act by the same
reflection, $m^{-1}m'$ centralizes the torus. It lies in the torus by
hypothesis. Thus $k=m'm^{-1}$ also lies in the torus.

Choose a torus point $T$ taking value $2$ on the negative root. In the dual
torus this uses the pairing of a root with its coroot, which is $2$, and a
square root of $2$ in $\mathbb C$. Conjugation by $T$ squares $Y$ and $Z$,
while conjugation by $mTm^{-1}$ squares every element of $U$.

The group argument is `lift_ratio_one`. For every $z\in U$, put
$d_z=z^{-1}kz$. Then $d_z^{-1}T d_z T^{-1}\in U$ since $T,k$ commute and
normalize $U$ (`shift_mem`). Apply this first to $z=X$. The identity
$d_X=ZY^{-1}$ gives

$$d_X^{-1}T d_X T^{-1}=(ZY^{-1})^{-1}Z^2Y^{-2}=Y d_X Y^{-1}.$$

Conjugating by $X$ shows $m a m^{-1}\in U$ for $a=d_{X^2}$. Consequently
$T a T^{-1}=a^2$. Applying `shift_mem` a second time, now to $z=X^2$, gives
$a\in U$, hence $k\in U$. Conjugation by $mTm^{-1}$ both fixes and squares
$k$, so $k=1$.

## Braid relations

`DualTits.HasBraidLifts` asks for one family of simple representatives
satisfying the braid relations. Under a dual splitting, uniqueness identifies
any other family with that one. This proves `HasBraidLifts.simpleLifts`,
with converse `SimpleLifts.hasBraidLifts`. For a base with at most one simple
root, the two alternating words have identical letters. Existence alone then
suffices by `simpleLifts_of_subsingleton`.
