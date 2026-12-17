# Weil subgroups for the split torus twisted by inversion

`Inversion.weilDatumEquiv` identifies the Weil subgroups in the inversion
example with the indices `Datum` of the simultaneous transfer rows. It
uses the actual local Weil group of a `PadicField` in universe zero with
the canonical field topology. The equivalence includes the trivial
character.

The specialization is derived from Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, I.1.5 pp. 8–9, I.1.13 pp. 23–24
and I.2.1–2 pp. 28–33, as explained in `Inversion.md`. The reduction to
the split dual torus, the trivial connected dual centralizer and the
root-free pairing takes place there. This module starts at the subgroup
condition in $\mathbb C^\times\times W_F$ and gives the equivalence and
the factor identities in those coordinates.

## Graphs

The connected dual centralizer is trivial, so projection of the subgroup
$H$ onto $W_F$ must be a topological isomorphism. With trivial central
cocycle, every $(z,w)\in H$ must satisfy $z^{-1}=z$. The type `Graph`
records both conditions. For any topological group $W$ the inverse of the
projection has the form $w\mapsto (g(w),w)$. Injectivity of the projection
shows this inverse preserves multiplication. Thus $g$ is a continuous
character satisfying $g^2=1$. Conversely each such character gives a
subgroup with the required projection. `graphEquiv` implements the
bijection and `graph_closed` gives closedness by expressing the graph as
the equalizer of two continuous functions to the Hausdorff group
$\mathbb C^\times$.

## From the Weil group to the transfer rows

`geometric` uses `geometricWeilReciprocityExistenceUniqueness` to select
the geometrically normalized isomorphism $W_F^{\mathrm{ab}}\to F^\times$.
Its composite with abelianization is the surjection `weilToUnits`, denoted
by $r$. The equivalence `weilCandidateCharacterEquiv` transports $g$ to
the character $\psi$ characterized by $\psi(r(w))=g(w)$. Surjectivity of
$r$ makes $g^2=1$ equivalent to $\psi^2=1$.

`squareClassEquiv` descends $\psi$ to a complex character $\chi$ of
$A=F^\times/(F^\times)^2$ by the quotient universal property. In the
other direction, each value $\chi([x])$ is its own multiplicative
inverse. The resulting units-valued character is constant on each
$x(F^\times)^2$, which is open by openness of the squaring map on
field units. This uses characteristic zero and allows residue characteristic
two. Both constructions are inverse by evaluation on representatives.

Composing the three equivalences gives `weilDatumEquiv`. For $\chi$
corresponding to $H$, `mem_iff_factor` states

$$ (z,w)\in H \quad\Longleftrightarrow\quad
   z=\operatorname{factor}(\chi,r(w)). $$

Consequently for $(a,v),(b,w)\in H$ the factor at $r(v)/r(w)$ is
$a/b$ by multiplicativity (`factor_ratio`). This recovers the normalized
character evaluation used by `Inversion.rows` from the Weil subgroup.
