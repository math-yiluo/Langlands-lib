# Equivariant approximation for a finite flat family

Write $S=\operatorname{Spec}R$ for a complete discrete valuation ring $R$ with
maximal ideal $I$ and fraction field $K$. Let $T\xrightarrow{\pi}C\to S$ be a
family with $\pi$ finite flat. Suppose $W\to S$ is finite flat and
$\mu:W\times_S T\to T$ preserves $\pi$. For example, $W$ may be a finite
étale group scheme acting on the family. No group structure is used by the
formulation, so it applies to an arbitrary such operation.

## The comparison

For a parameter $u:B\to C$ write $T_u=B\times_{u,C,\pi}T$.
`actOnFiber` applies $\mu$ to the $T$-coordinate of a point of $T_u$, keeping
its $B$-coordinate. `IntertwinesFiberAction` requires a comparison to commute
with this operation on all scheme-valued points for which the two actions
are defined. For parameters with the same structure map $b:B\to S$ and a
comparison over $B$, both actions are defined for exactly the same pairs of
points. Thus the test includes the universal point on $W\times_S T_u$ and
expresses equivariance as a scheme identity.

`IsAdicCoverIso` requires the isomorphism to be over $B$, to intertwine the
operation, and to preserve the $T$-coordinate on every test over $R/I^{j+1}$
for $0\leq j\leq m$. Here `FactorsModPow` uses the index convention of
`AdicAffinePoints`. Since the two coordinates determine a pullback point,
the last requirement is precisely the canonical comparison whenever the
parameters coincide at the indicated level. `restrictCover` is the map
$T_{u\circ r}\to T_u$ induced by $r:D\to B$.

## Uniform bound

`Langlands.AlgebraicGeometry.DvrEquivariantApproximationStatement` fixes a
section $a:S\to C$ with $T_a$ étale over the generic point of $S$. For every
$m$ it asks for $N>m$ working for every finite flat $b:B\to S$ and every
$a':B\to C$ over $S$ agreeing with $a\circ b$ over $R/I^{N+1}$. Agreement is
tested on all $Z\to B$ over that quotient. The conclusion is an isomorphism
$T_{a'}\simeq T_{a\circ b}$ satisfying `IsAdicCoverIso` at index $m$. For
every $r:D\to B$ it also gives an isomorphism with the same properties
on $D$ commuting with the two restriction maps. There is no flatness
requirement on $r$ and no étaleness requirement on the special fibre.

## Origin

This formulation generalizes the approximation problem in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §3.5, printed pp. 43–44, the cartesian
diagram and Lemma 3.5.2 (`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
The proposed deduction uses lifting into $T_a$ with a precision bound uniform
in finite flat sources. The canonical comparison on the thickening supplies
the approximate map from $T_{a'}$. Agreement on the closed fibre can detect
invertibility of the resulting map over $B$. Uniqueness at an intermediate
precision applied with source $W\times_S T_{a'}$ gives the action identity.
This explains the two finite flat hypotheses and why the operation need not
be split. The module defines the comparison and states the result.
