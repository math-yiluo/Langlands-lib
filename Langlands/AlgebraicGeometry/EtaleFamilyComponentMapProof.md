# Recognizing the map of étale component sheaves

`Langlands.AlgebraicGeometry.etaleFamilyComponentMap` proves
[`EtaleFamilyComponentMapStatement`](EtaleFamilyComponentMap.md).
Write $Q_N$ and $Q_{N'}$ for the two quotient sheaves and $\pi_N,\pi_{N'}$
for their projections from the constant sheaf of $M$. The two `Realizes`
hypotheses supply geometric descriptions of these sheaves. The comparison
uses the same label $m\in M$ in both descriptions.

## From projections to geometric values

For the open relations $N\le N'$, the
[quotient theorem](EtaleRelationQuotientProof.md) `etaleRelationQuotient`
gives a unique epimorphism $f:Q_N\to Q_{N'}$ with
$f\circ\pi_N=\pi_{N'}$. It also gives `Presents` for $\pi_N$.
Fix a geometric point $p$ and choose a pointed étale neighbourhood $(U,t)$
using nonemptiness of the cofiltered category of neighbourhoods. Write
$[m]_{N,p}$ for the germ of the projection of the constant label $m$
there. By `Presents` every element of $(Q_N)_p$ has this form.
Naturality of passage to the stalk and the projection identity give
$f_p([m]_{N,p})=[m]_{N',p}$ (`map_germ`).

Take **any** identifications $e,e'$ satisfying the two `Identifies`
conditions. The lemma `actions` computes
$$
e'_p(f_p([m]_{N,p}))=q'_p(m)=i_p(q_p(m))=i_p(e_p([m]_{N,p})).
$$
This proves the stalk formula by surjectivity. For a section $a$ over
any étale test $V$ and any lift $z$ of $p$ to $V$, naturality identifies
the germ of $f_V(a)$ at $z$ with $f_p$ applied to the germ of $a$.
The stalk formula therefore gives the section formula in `RealizesMap`.
Using the witnesses from `Realizes` now proves that $f$ realizes $i$.

## Uniqueness with varying identifications

Suppose $g$ also realizes $i$. Use the identifications witnessing this
for $g$ when applying `actions` to $f$. For every section $a$ on $V$,
both images have the same values $i_p((\mathrm{values}\ e\ V)(a)(p,z))$
at all lifts. The target `Identifies` condition makes
$\mathrm{values}\ e'\ V$ injective, so $g_V(a)=f_V(a)$. Extensionality
on sections and tests gives $g=f$. Thus the maps realizing $i$ and the
epimorphisms commuting with the projections each consist of the single
map $f$, proving both uniqueness and the equivalence.
