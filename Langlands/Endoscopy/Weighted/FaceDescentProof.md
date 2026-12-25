# Centralizer descent with a change of twisted heights: proof

The module `Langlands.Endoscopy.Weighted.FaceDescentProof` proves
`FaceDescentStatement` of `Langlands.Endoscopy.Weighted.FaceDescent`, the
pointwise formula behind Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.1.5, pp. 194–195; see `FaceDescent.md` for the
conventions and sources. The first half, `FaceSectionsStatement`, is the
theorem `faceSections` of `FaceSectionsProof`. This module proves the second
half, `DescendModificationStatement`, from `ModifiedProjectionStatement` and the
signed descent part of `SignedProjectionStatement` (`descendModification_of`),
and the final theorem `faceDescent` applies this to the Library proofs of those
two statements.

Notation: $R',b$ are the twisted roots and Levi space, $R,a$ the centralizer
roots and Levi space with $b\subseteq a$. For a face $Q$ of $R'$ in $b$ with
representing point $x_Q\in b$, put $B=\operatorname{posSet}(R,x_Q)$,
$R_B=\operatorname{leviRoots}(R,B)$ and
$z_Q=\operatorname{centralSpace}(R'_Q)$. For $L$ in the support at $Q$, let
$T$ be the descent section of $R_B$ at $L$, so that `D.selected Q L` is
$B\cup T$.

## Change of heights

`modified_eq_add_change`: directly from the definition,
`modified b K β s = modified b H' β s + 1 • (K - H')`.

## Selected weights

`FaceSections.twistedWeight_selected`: for $L$ in the support, the weight in
$\operatorname{leviRoots}(R_B,T)$ of
$S\mapsto\mathrm{modified}(a,H,\alpha,t)(B\cup(T\cup S))$ is
`retainedWeight R a H α t (B ∪ T)`. Indeed $B\cup T$ is a face of $R$ in $a$
(`FaceSections.selected_mem_faces`), so `RestrictModificationStatement` applies
to it. Its left side becomes the weight above because
$\operatorname{leviRoots}(R,B\cup T)=\operatorname{leviRoots}(R_B,T)$
(`HeightBlock.leviRoots_union`) and $(B\cup T)\cup S=B\cup(T\cup S)$; its right
side is the definition of `retainedWeight`.

## Weights on twisted faces

`FaceSections.onFace_eq_sum`: suppose $H_0$ and
$\mathrm{modified}(a,H,\alpha,t)$ satisfy `SignedUnder`, $-H$ is a positive
orthogonal set and every $\alpha_i$ lies in $R$. Then for every face $Q$,

$$
\mathrm{onFace}(R',b,H_0,Q)=\sum_{L\in\mathrm{support}(Q)}d(b,z_Q,a,L)\,
\mathrm{retainedWeight}(R,a,H,\alpha,t,B\cup T).
$$

`RestrictProjectionStatement` at the point $x_Q\in b$, together with
$\operatorname{posSet}(R',x_Q)=Q$, gives `SignedUnder` for $R'_Q$, $R_B$ and
the restrictions $S\mapsto H_0(Q\cup S)$ and
$S\mapsto\mathrm{modified}(a,H,\alpha,t)(B\cup S)$. The root sets $R'_Q$ and
$R_B$ have Levi spaces $b$ and $a$ (`isRootSet_leviRoots`,
`isLeviSpace_leviRoots_of_mem_faces`), the center inclusion is the field
`centers` and the offset is transverse by the field `transverse`. So
`SignedDescentStatement` writes the left side, by definition of `onFace` the
weight of $S\mapsto H_0(Q\cup S)$ in $R'_Q$, as `descentWeight` for $R_B$, $b$,
$z_Q$, $a$ at the offset. In that sum over the Levi spaces of $R_B$, the terms
with $d(b,z_Q,a,L)=0$ vanish, and each remaining term is a term of the right
side by the selected weights.

## Assembly

`descendModification_of`: by `ProjectModificationStatement`,
$H_0=\mathrm{modified}(b,H',\beta,c\,t)$ and $\mathrm{modified}(a,H,\alpha,t)$
satisfy `SignedUnder`; its first components show that $H_0$ is a signed
height. The difference $K-H'$ is a signed height, with $U=K$ and $V=H'$. By
the change of heights, the left side of `DescendModificationStatement` is the
weight of $H_0+1\cdot(K-H')$. `SeparateHeights` at line parameter $1$, where
the factor $1^{\operatorname{faceDegree}}$ equals $1$, writes it as
$\sum_Q f_Q(k_Q)\,\mathrm{onFace}(R',b,H_0,Q)$, and the face weights expand as
above.

`faceDescent_of` derives `FaceDescentStatement` from
`ModifiedProjectionStatement` and `SignedProjectionStatement`, and
`faceDescent` applies it to the Library proofs of these statements: the theorem
`modifiedProjection` of `Langlands.Endoscopy.Weighted.ModifiedProjectionProof`
and the theorem `signedProjection` of
`Langlands.Endoscopy.Weighted.SignedProjectionProof`.
