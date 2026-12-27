# Transporting a restriction between matching spaces

The Weyl compatibility used in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.4.12 p. 97 compares an elliptic list
on a Levi with the pair coordinates of the ambient diagram. The following
linear algebra criterion lets one check a restriction in pair coordinates
and transport it to the elliptic list. It is derived from
[RowRestriction](RowRestriction.md), [LeviRows](LeviRows.md) and the
finite substitution of [CompositeRows](CompositeRows.md).

## Weights and substitutions

Let $m$ match $A$ to $B$ and $n$ match $C$ to $E$. Suppose $c$ and $r$ are
linear equivalences on the corresponding orbital quotients, from $A$ to
$C$ and from $B$ to $E$. `RowPermutation m n c r` chooses for every regular
row $k$ of $n$ a regular row $j$ of $m$ and a unit $b$ with
$E_k(r y)=b B_j(y)$. Write $p=m_j$ and $q=n_k$ for their finite
coefficient vectors. The permutation is a bijection $e$ from the support
of $p$ onto that of $q$, with units $d_i$ such that

$$ A_i(x)=d_i C_{e(i)}(c x),\qquad q_{e(i)}=b p_i d_i. $$

All choices can depend on $k$. We also require that for each index outside
the support of $q$, the corresponding $C$ evaluation is a finite linear
combination of $A$ evaluations after $c^{-1}$. This is a sufficient
condition on the source identification. An index absent from a final row
may still occur in an individual summand before cancellation.

`RowPermutation.identification` builds `Identification`, which allows
finite substitutions $U,V$ in place of the permutation. On the support of
$p$, $U$ must send each evaluation to a combination supported on the
support of $q$ after $c$. In reverse, $V$ must express every evaluation
after $c^{-1}$. The vectors satisfy $q=b U(p)$ and $p=b^{-1} V(q)$,
extending substitutions linearly. The proof takes the weighted singleton
at $e(i)$ and the inverse weighted singleton at $e^{-1}(j')$, uses the
given expansions elsewhere in the reverse direction and reindexes both
sums. Empty supports are allowed. `RowPermutation.refl` uses the identity
and the unit weights. `Identification.full` gives `FullRestriction`.

## Transport of the separating rows

Suppose there is also a primed identification and a `Restricts` comparison
from $n$ to $n'$ along equivalences $u,v$. `Identification.transport`
gives `Restricts` from $m$ to $m'$ along $c'^{-1}u c$ and $r'^{-1}v r$.
The image of the separating set under the primed row choice separates
classes by the evaluation identity and injectivity of $r'$. Given a row
there, take a preimage and the comparison on that row. If its scalar and
substitution are $a,w$, the transported scalar is $b'^{-1}a b$ and the
substitution is $V'w U$. The forward support condition permits application
of the middle evaluation identity. The reverse evaluation identity holds
for every term of the resulting sum. Associativity of finite substitution
gives the coefficient equality. This argument requires no existence of
matching tests. The geometric row identifications remain hypotheses.
