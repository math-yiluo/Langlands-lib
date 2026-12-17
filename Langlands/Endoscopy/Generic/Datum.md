# A representative of a Whittaker datum

AGIKMS, *Local intertwining relations and co-tempered A-packets*,
arXiv:2410.13504v3, §1.2, p. 17, writes a Whittaker datum as
$(B^\circ,\chi)$ for an $F$-rational Borel and a nondegenerate
character of its unipotent radical. Appendix D.1, p. 180, fixes
such a datum for a quasi-split connected reductive group.

`RationalBorel F X` supplies a connected reductive group scheme $G$,
an $F$-defined geometric Borel $B\hookrightarrow G$, and the geometric
unipotent radical $N\hookrightarrow B$. The Borel witnesses
quasi-splitness. An isomorphism of topological groups identifies $G(F)$,
with its rational point topology, with the group $X$ used for the
representations. `subgroup` and `U` take the images of $B(F)$ and $N(F)$
in $X$ along these maps.

`WhittakerDatum F X` adds a continuous unitary character
$\chi:U\to\mathbb C^\times$. We use the stabilizer formulation of
nondegeneracy. In the Borel, the stabilizer under conjugation must be
$Z(X)U$. Conjugation by $U$ fixes every character of $U$. Thus in the
quotient of the Borel by $U$ the condition says that the stabilizer is
precisely the image of the center, as in the connected case of Remark
2.1.2, p. 34. This definition uses no choice of root vectors or splitting.

The data are representatives, with the actual subgroup and character
available as `w.U` and `w.χ` for `SmoothStrong` and `ContinuousStrong`.
We do not quotient by conjugation. The definition uses a field with a
topology and makes sense beyond the characteristic-zero local field
setting of D.1. It gives no existence assertion in that generality.
