# Endoscopic root correspondence for the Weil transfer data

`Langlands.Endoscopy.TransferFactor.Weil.endoscopicRootCorrespondence` proves
`Weil.EndoscopicRootCorrespondenceStatement` from `WeilTorusTransportStatements`.
Write $Y_H$ and $Y_G$ for the cocharacter lattices of the two pinned tori over $K$.
For each root $\beta_j$ of $H$ the proof finds a root $\alpha_i$ of $G$ with
$$
  \ell(\beta_j^\vee)=\alpha_i^\vee,\qquad
  \langle\alpha_i,\ell y\rangle=\langle\beta_j,y\rangle\quad(y\in Y_H).
$$

Langlands and Shelstad, *On the definition of transfer factors* (1987), §1.2 (ii)
and (iv)(b) on p. 5 and the first paragraph of §1.3 on p. 6 of the retained text,
identify the dual groups by based root data and describe the transport of coroots,
Weyl groups and roots after aligning the pairs. The source is
`langlands-shelstad-1987-definition-transfer-factors`, SHA-256
`ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`.
The proof starts with the aligned matrix embeddings in `Weil.IsQuasiSplitTransferData`.
It derives the equality of the root functionals by a finite-order calculation, without
assuming the Weyl group inclusion or constructing the isomorphisms of pairs in §1.3.
It works over the fields of the Lean statement. All arguments about normalizers of
algebraic groups take place over $\mathbb C$.

## The common torus and the dual roots

The fields `dualG` and `dualH` supply two `Cover.PinnedDualGroup` structures and
identify $j_G,j_H$ with their `torusEmbedding` maps. The matrix groups are the
fibres at $1$ of `L.group` and `D.group`, respectively. The inclusion `D.le` puts
$\widehat H$ inside $\widehat G$. The field `IsCompatibleDualTori.torus` gives
$j_G(t)=j_H(t\circ\ell)$, so the image of $j_G$ lies in that of $j_H$. Each point
of the latter lies in $\widehat G$ and commutes with the former. Thus `centralizer_le`
from the splitting of $\widehat G$ gives the reverse inclusion.

For either original root pairing $P$, `PinnedDualGroup.datum` identifies the
root datum of the complex pinning with `P.flip`. The complex roots are therefore
the coroots of $P$, and their coroots are the roots of $P$. In particular the
complex root indexed by `datum.indexEquiv.symm i` corresponds to `P.coroot i`.
For $H$, `IsCompatibleDualTori.positive` supplies the image of each positive
coroot. The lemma `coroot_image` applies it to one of the two signs and uses
closure of the coroot set of $G$ under negation. Fix the resulting indices $j,i$.

## Comparing reflections

`transport` conjugates lattice automorphisms by `datum.weightEquiv`.
`transport_reflection` uses `RootPairing.Equiv.weightEquiv_reflection` to identify
the reflection in the complex root with `P.coreflection i`, the action on
cocharacters determined by the original root and coroot. In `conj_torus`, the
point action is precomposition with the transported **inverse** of `weylAction`,
since that character action pulls back along inverse conjugation. The proof
checks all character values using `characterValues_torusPoint`.

`normalizes_iff` compares the matrix and algebraic normalizers. Injectivity of the
matrix representation on points and `PinnedDualGroup.torusPoint_surjective` identify
the preimage of the embedded torus with all points of the pinned torus.
`Subgroup.comap_normalizer_eq_of_le_range` and `normalizerPointsInfiniteField`
then give the equivalence. By `IsRootDatumOf.exists_reflectionRepresentative`,
`lift_reflection` produces a matrix $g\in\widehat H$ acting on its torus by
precomposition with $s_j=\operatorname{coreflection}_H(j)$, an involution.

This same matrix normalizes the ambient torus. In `action_of_normalizer`, the
field `dual_eq` of the pinned dual group of $G$ realizes $g$ by a complex point.
The proof obtains an automorphism $a$ of $Y_G$ giving the action by precomposition.
If $s_i=\operatorname{coreflection}_G(i)$, then $p=s_i a$ has finite order.
Indeed, both factors come from the full normalizer image on the character lattice
of the complex torus, finite by `splitTorusWeylImageFinite`. For $s_i$ the proof
again uses `IsRootDatumOf.exists_reflectionRepresentative`.

Computing conjugation by $g$ on $j_G(t)=j_H(t\circ\ell)$ in both ways and using
injectivity of $j_H$ gives $t(a(\ell y))=t(\ell(s_j y))$ for every $t$ and $y$.
In `intertwine`, `DualTits.eq_of_forall_dual` gives $a(\ell y)=\ell(s_j y)$.
Thus both $a$ and $s_i$ negate $x=\ell(\beta_j^\vee)=\alpha_i^\vee$.
The final lemma `pairing_eq` computes
$$
  p x=x,\qquad p^m(\ell y)=\ell y + m d x,\qquad
  d=\langle\beta_j,y\rangle-\langle\alpha_i,\ell y\rangle .
$$
For some positive $m$ we have $p^m=1$. Pairing $m d x=0$ with $\alpha_i$ gives
$2md=0$ in $\mathbb Z$, hence $d=0$. This works for every cocharacter, including
ones outside the span of the coroots.
