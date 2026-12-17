# The standard real classical embedding and its discrete parameters

`Langlands.Endoscopy.Real.StandardClassical` implements the simple classical data in Arancibia–Mœglin–Renard (AMR), *Paquets d’Arthur des groupes classiques et unitaires*, Toulouse 27 (2018), §9.1, pp. 1071–1072, (9.1) and Appendix A.1–3, pp. 1089–1092 (`arancibia-moeglin-renard-2018-paquets`). These are the standard Sp and SO cases of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin (AGIKMS), arXiv:2410.13504v3, Appendix E.2–4, pp. 197–200 (`agikms-2410-13504-v3-pdf`). Simplicity here means a single endoscopic datum of one of the following types. It puts no bound of one on the number of constituents.

Write $n=m+1$. The model of an orthogonal group is unchanged up to isomorphism if both signs of its quadratic form are reversed. The table lists signatures in the order used in AMR.

| Constructor | Real points | Complex dual | Standard degree | `EqualRank` |
|---|---|---|---|---|
| `bc .sp m` | $Sp(2n,\mathbb R)$ | $SO(2n+1,\mathbb C)$ | $2n+1$ | always |
| `bc .oddSO m` | $SO(n,n+1)$ | $Sp(2n,\mathbb C)$ | $2n$ | always |
| `evenSO m d r hr`, $d>0$ | $SO(n,n)$ | $SO(2n,\mathbb C)$ | $2n$ | $n$ even |
| `evenSO m d r hr`, $d<0$ | $SO(n-1,n+1)$ | $SO(2n,\mathbb C)$ | $2n$ | $n$ odd |

`Points` uses the topological matrix groups `SplitBC.points` or `EvenOrthogonal.special`. In the latter the middle plane has form $\langle 2,-2d\rangle$ after $m$ hyperbolic planes. Thus the single test $(-1)^n d>0$ implements both even cases. In particular the compact binary torus is allowed. The split binary torus, whose twisted endoscopic datum is not elliptic (AMR p. 1095), does not pass this test.

## The embedding

`LGroup` is the semidirect product of `Dual` with `RealWeil`. For the even group, the action uses `realDiscriminant` from the action on $r^2=d$, followed by conjugation by the middle reflection if the sign is negative. On the other groups the action is trivial. The GL coordinate `standard` sends $(h,w)$ to the defining matrix of $h$ in the split B and C cases, including the trivial quadratic choice for Sp (AMR p. 1092). In the even case it sends it to the matrix of $h\epsilon^{[\chi_d(w)=-1]}$ in `orthogonalBasis`, via `EvenOrthogonal.standard` and `orthogonalGL`. The remaining Weil coordinate is $w$. The example identifying `image` with `OrthogonalSection.toGL` is by definition.

`SameRestriction` asks that the composite with the dual inclusion into the semidirect product be exactly the defining representation `inclusion`. `standard_restriction` computes this at $(h,1)$ by evaluating the discriminant and component maps at one. Thus an alternative GL coordinate satisfying this test and `standard` have identical restrictions in the same basis. This supplies the restriction condition of AGIKMS Proposition E.4.1 when its principal-datum hypotheses hold. No assertion of principality for even SO or of invariance of transfer is made.

## The parameter and its orbit

`DiscreteParameter` uses an actual homomorphic section of the Weil projection. It requires `EqualRank`, finite centralizer **in the dual group** (the preimage of the centralizer in the semidirect product), and the archimedean `Parameter.IsL` and compact-closure tests on the faithful standard image. The latter realize admissibility and boundedness in standard coordinates. `toGL` and `tempered` package that image as a tempered `Parameter.LRep`. There is no assertion that this is discrete for ordinary GL. For the compact binary torus the dual action includes inversion, so literal finiteness tests the fixed points of that action.

`Related φ ψ a` implements the conjugacy equation after applying the indicated component to the dual coordinate. Taking $a=1$ tests ordinary dual conjugacy. `Fixed` takes $a=-1$ and the same section twice. The component acts trivially in B and C, so the identity transporter works (`fixed_bc`). In even dimension the equation is definitionally `OrthogonalSection.Stable` (`fixed_evenSO`). This distinguishes one special class from two in the full orbit. `outer` gives the corresponding action on the actual real points.

`TwistedDiscrete` is an explicit block hypothesis for the discrete twisted representation of AMR p. 1089. It uses the parameter description behind AMR pp. 1073–1074 and 1092, with the Arthur factor trivial. A linear equivalence exhibits a sum of pairwise inequivalent irreducible real Weil representations, each with invariant nondegenerate form, symmetric except for the alternating type for odd SO. The orthogonal pair of distinct lines is counted as two constituents. This is a way to supply the twisted elliptic block data. Deducing the decomposition from the centralizer and identifying the associated **normalized** induction with the twisted elliptic representation under real GL correspondence are separate application steps. No twisted endoscopic identity is used here.

For `spTwo` the defining SO representation has degree three. `spTwo_image` evaluates the standard image on every Weil element and proves that it is tempered and reducible. Irreducibility would contradict `RealWeil.irreducible_finrank_le_two` after computing the dimension of the column space. This is a specialization for every supplied discrete parameter, without an existence assertion.
