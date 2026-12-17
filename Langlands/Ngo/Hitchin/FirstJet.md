# Interpolation of Hitchin coefficients

`Langlands.Ngo.Hitchin.firstJet` proves `FirstJetStatement`. For a smooth,
proper, geometrically connected curve $X/k$ of genus $g$ and a line bundle
$D$ of degree greater than $2g$, every section of the coefficient scheme
over a closed subscheme $Z=\operatorname{Spec} R$ with $\dim_k R\le 2$
extends to $X$. The presentation of the coefficient scheme has terms
$M_i=E_i\otimes D^{\otimes w_i}$ with positive integral weights and a common
surjective finite étale cover trivializing the $E_i$.

The case of a first infinitesimal neighbourhood over an algebraically closed
field comes from Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS **111** (2010), Lemma 4.7.2, pp. 64–65. The proof below uses
only the bound on $\dim_k R$ and works over an arbitrary field.

## Vanishing for one weighted term

`FirstJet.divisor` identifies the source of the closed immersion with its
scheme-theoretic image. The image is finite and flat over the field and
locally of finite presentation. The Cartier criterion for smooth relative
curves gives an invertible ideal $J$, and the space of functions on the
image has dimension $\ell=\dim_k R$.

Fix one term $M=E\otimes D^{\otimes w}$. Write $\omega=\Omega^1_{X/k}$,
$P=J\otimes D^{\otimes w}$ and $L=P\otimes\omega^\vee$.
`twistedVanishing` uses the degree of the dual of the ideal of an
effective Cartier divisor and the degree of the canonical bundle to get
$$
\deg L=-\ell+w\deg D-(2g-2)\ \ge\ \deg D-2g>0.
$$
The isomorphisms `tensorIso` and `powerIso` compare the sheafified tensors
in the presentation with the monoidal products in the cohomology lemmas.
Reordering the factors gives $J\otimes M\simeq E\otimes P$.
Tensoring by $\omega^\vee$ is an equivalence, so to kill all morphisms
$J\otimes M\to\omega$ it suffices to kill the functionals
$E\otimes L\to\mathcal O_X$.

`splitTwist` tests these functionals on a connected splitting cover.
Indeed, `connectedSplit` chooses a nonempty connected component of the
given cover. It is open and closed by local Noetherianity, and its image
is open by étaleness and closed by finiteness. Connectedness of $X$ makes
the restricted cover surjective. Its source is smooth, connected and
regular, hence integral. `positivePullback` applies the degree formula for
the pullback of an ample line bundle. The rank over the generic point is
positive since that fibre is nonempty, so the pullback of $L$ still has
positive degree.

On this integral curve, a nonzero functional on the pulled-back line
would give a zero divisor whose associated line tensored with the
pulled-back line is trivial. Taking degrees contradicts positivity
since the divisor has nonnegative degree (`noFunctional`). The free
factor replaces the line by a coproduct of copies of it (`freeTwist`).
Faithfulness of flat surjective pullback then gives the desired
vanishing on $X$, without division by the degree of the cover.

The rank hypothesis makes $E$ finite locally free, hence so is
$A=J\otimes M$. `serreVanishing` identifies the dimension of the dual of
$H^1(X,A)$ with that of $H^0(X,A^\vee\otimes\omega)$ by Serre duality.
The latter space identifies with $\operatorname{Hom}(A,\omega)$.
Finite dimensionality now gives $H^1(X,A)=0$.

## Lifting sections

For $j:Z\hookrightarrow X$, `unitSurjective` uses the image $B$ of ideal
multiplication $J\otimes M\to M$. The short exact sequence for the
surjection $J\otimes M\to B$ gives $H^1(X,B)=0$ since the kernel has
vanishing $H^2$ on a Noetherian curve. The closed immersion unit lemma
identifies $B$ with the kernel of the surjective unit $M\to j_*j^*M$
for tensor pullback. The long exact sequence gives surjectivity on global
sections. Uniqueness of left adjoints transports this to the usual pullback
unit.

`restriction` pulls a lifted section back along the identity of $X$.
Compatibility of pullback with composition and equality of morphisms shows
that its restriction by `PulledSection.map` is the prescribed section.
Finally `firstJet` chooses such a lift for each index. Naturality of
`LinearStructure.equiv` identifies restriction of the resulting point of
the coefficient scheme with the original point over $Z$.
