# The unramified internal factor and composition of parameters

`Langlands.Endoscopy.Cover.LeviUnramifiedCompositionStatement` isolates the
character and composition calculation in the proof of Theorem 4.7.1 of
Fintzen–Kaletha, *Supercuspidal representations and types via double covers
and the Fourier–Weil representation*, arXiv:2611.31396v1, §4.7, p. 66.
It takes the ordinary torus correspondence with its induction normalization
as input. It makes no assertion about the construction of representations,
packets or their parameters.

## Using the calculation

Take the twisted Levi $M=G^0$ in $G$ and a maximal torus $S$ of $M$ over
a locally compact nontrivially normed ultrametric field $F$ of characteristic
zero. Fix a normed finite Galois extension $K/F$ splitting $S$. Supply a
largest central subtorus $Z$ of $M$, a factorization $Z\to S\to M$ of its
inclusion and an abelianization $a:M\to T$. The conclusion gives maximality
of $S$ in $G$ and Galois stability of the complementary roots. Write
$A,C,D$ for the cover data on the internal roots $R(S,M)$, complementary
roots $R(S,G)\setminus R(S,M)$ and all roots $R(S,G)$. Tildes denote
the corresponding groups of the double covers and $p$ their projections.

For every symmetric internal root assume that the pair field has a
uniformizer which is also a uniformizer of the root field. The conclusion
supplies unramified internal χ-data $\alpha$, their genuine character
$\delta$ and a continuous homomorphic section $s$ with $\delta(s(t))=1$.
The open quotient homomorphism
\[
 m:\widetilde A\times_{S(F)}\widetilde C\longrightarrow\widetilde D
\]
is over $S(F)$ and has diagonal sign kernel. The induced topological group
isomorphism $e(y)=m(s(p_C y),y)$ preserves the base and sign.

Choose any central weight datum $E$ on $T$ as in `IsLeviWeightDatum`.
Such a datum exists. The reduction $\pi:C\to E$ sends a root to its
restriction to $Z$. The signed sum condition uses the weight labels with
multiplicity. The map $g:\widetilde C\to\widetilde E$ is its continuous
genuine lift, and $l(y)=(g(y),j(p_C y))$ is the lift to the Levi cover
$\widetilde M=\widetilde E\times_{T(F)}M(F)$, where $j:S\to M$.

Supply continuous χ-data $\beta=\chi_0$ on $E$. Their existence is part
of the conclusion. Use $\alpha$ internally and the norm inflation
$\pi^*\beta$ on the complement. This gives continuous χ-data $\chi$ on
the full root set. Let $\theta_0$ and $\theta_\chi$ be the resulting
genuine characters for $\beta$ and $\chi$, and $\theta_M$ the pullback
of $\theta_0$ to $\widetilde M$. Then
\[
 \theta_\chi(m(x,y))=\delta(x)\theta_M(l(y)),\qquad
 \theta_\chi(e(y))=\theta_M(l(y)).
\]
For an ordinary character $\theta'$ of $S(F)$ put
$\theta=\theta_\chi\cdot(\theta'\circ p_D)$. Thus the character to use
on $\widetilde D$, evaluated at $e(y)$, has value
$\theta_M(l(y))\theta'(p_C y)$.

## Weil coordinates

Use a reduced split pairing of $S$ in $G$, a base, a topological group
$W$ mapping continuously onto $\operatorname{Gal}(K/F)$ via $q$, an
Artin family for $D$ and a pinned matrix realization of the ordinary
L-group of $G$. The homomorphism $L_0$ on ordinary cocycles must satisfy
`IsOrdinaryTorusLLC` and `D.IsInductionCompatible`. For each Tits system
$V$ of $D$, the statement supplies a normalized genuine correspondence
$H$, a gauge $p$ and a canonical embedding $f$ in that gauge. It gives
existence of a classical matrix part for $\chi$ and works with **every**
such matrix part. For each one it gives an injective continuous ordinary
L-homomorphism $\xi$ realizing it.

For each $\theta'$ there exists an ordinary cocycle $r$ with
$L_0(r)=\theta'$. For every such representative one can choose a lift
$\psi$ in the class $H_p(\theta)$ such that, writing the two Weil forms
in their respective coordinates,
\[
 \xi(r(w),w)=f(\psi(w)_{\rm left},w)\qquad(w\in W).
\]
In particular the right side uses the twist for **all** the roots. The
identity follows by taking the twist parameter for $\theta_\chi$ that
realizes the chosen classical matrix part and multiplying its torus
coordinate by $r(w)$. Changing the representative may change the lift.

The ingredients from Kaletha, *On L-embeddings and double covers of tori
over local fields*, Amer. J. Math. 148 (2026), are §3.2, Theorem 3.4.3
and its normalization (pp. 1244–1246), Remarks 3.4.10 and 3.6.3(3),
(4.1.1), Definition 5.3.5 and §§5.4–5.5, Fact 6.1.7, Definition 6.4.1,
Lemma 6.4.2 and Remark 6.4.6. The use of the central weight presentation
and the internal section combines `LeviWeightCoversStatement` and
`LeviRootSumStatement`. The parameter calculation combines
`ChiDataComparisonStatement` with `GenuineCorrespondenceStatement`.
