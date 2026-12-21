# Admissible tori, images of strongly regular points and local relevance

This module defines, for a realization `R : Realization D` of a global
endoscopic datum (`Langlands.Endoscopy.Global.Setting`) and a place $v$ of $F$,
when a point of $G'(F_v)$ is a strongly $G$-regular image of a point of a
component of the local K-group $G_v$, and from this local relevance
(Arthur, *A stable trace formula I*, §4, p. 57; Langlands–Shelstad, *On the
definition of transfer factors*, (1.3)).

## Points of the local K-group

`S.localStar v` is the quasi-split inner form $G^*_v$ given by the local
quasi-split twist of the K-group at $v$, and `S.localComponent v j` the
component $G_{v,j}$ of the local K-group, for $j$ in its index set.

`S.StronglyRegularAt v p` says that the full centralizer of
$p\in G^*_v(F_v)$ (`Descent.fullCentralizer`) is a torus: $p$ is strongly
regular.

`S.StablyMatches v p j y` compares $p\in G^*_v(F_v)$ with $y\in G_{v,j}(F_v)$:
for every frame $f$ of the local quasi-split twist, the isomorphism
$\psi=f.\psi(\mathrm{none},\mathrm{some}\ j)$ from $G_{v,j}$ to $G^*_v$ over
$\bar F_v$ carries the geometric point $y$ to a conjugate of $p$ in
$G^*_v(\bar F_v)$. The frames of an inner class differ by inner automorphisms,
so this is the usual stable conjugacy of $p$ with $y$ through the inner twist.

## Admissible isomorphisms of tori

A term `e : R.AdmissibleTorus v` consists of a maximal torus $T'$ of $G'_v$
(`source`), a maximal torus $T$ of $G^*_v$ (`target`), an isomorphism of
$F_v$-tori `iso : T' ≅ T`, and the admissibility condition of
Langlands–Shelstad (1.3): there is $x\in\widehat G$ such that, for every point
$z$ of the dual torus of $T$,
\[
  x\,\hat\xi_{T'}\bigl(\widehat{\mathrm{iso}}(z)\bigr)\,x^{-1}=\hat\xi_T(z),
\]
where $\hat\xi_{T'}$ and $\hat\xi_T$ are the dual embeddings of the local dual
models of $G'_v$ and $G^*_v$, and $\widehat{\mathrm{iso}}$ is the dual of the
isomorphism (`dualPullback` of its base change to $\bar F_v$). Thus the dual of
the isomorphism is induced by an embedding of $\widehat T$ into $\widehat G'$
composed with conjugation in $\widehat G$, as in loc. cit.

`e.point t` is the image in $G^*_v(F_v)$ of a point $t\in T'(F_v)$.

## Images and relevance

`R.IsImage v y' j y` says that $y'\in G'(F_v)$ is a strongly $G$-regular point
with image $y\in G_{v,j}(F_v)$: there are an admissible isomorphism $e$ and
$t\in T'(F_v)$ with $t=y'$ in $G'(F_v)$, $e(t)$ strongly regular in $G^*_v$, and
$e(t)$ stably conjugate to $y$ through the inner twist.

`R.IsRelevantAt v` says that some point of $G'(F_v)$ is such an image of a
point of some component $G_{v,j}$ (Arthur, p. 57: $G'$ is locally relevant to
$G$ at $v$ if some strongly $G$-regular stable class of $G'_v$ is the image of
a class in $\bigsqcup_j \Gamma_{\rm reg}(G_{v,j})$). `R.IsRelevant` is
relevance at every place.
