# Quasi-automorphic characters and meromorphic continuation

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.4.1, pp. 1175–1177, define quasi-automorphy on p. 1176. The last paragraph
of the proof of the proposition on p. 1177 deduces meromorphic continuation
by induction on this definition. `QuasiAutomorphicContinuationStatement`
expresses that deduction. Its automorphic case uses the discrete spectrum
of X.5.1, pp. 1205–1206.

## Spherical and discrete labels

Fix a number field $F$. The finite set `V` lists only the finite places
omitted from the Euler product. `Outside V` indexes the remaining finite
places. The models in `SphericalSystem` use a common group `W` acting on
the dual data, with chosen images `Fr v` of Frobenius. A `FrobeniusFamily`
is a family of semisimple matrix representatives $x_v$ with
$(x_v,\mathrm{Fr}_v)\in{}^LM$. A change of representatives acts by
$\widehat M$-conjugation independently at each place.

A `SphericalModel` realizes $M$ as a smooth connected reductive group
scheme over $F$. It uses the adelic twisted datum `B` and proper Levi terms
`P` of `Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete`.
Take coordinates with $\theta$ preserving the outside level $K^V$ and
$\omega$ trivial there. Both preserve the rational-point conditions
expressed by `rational_θ` and `rational_ω`. The dual realization `R` and
cocycle `b` are supplied with the model.

The Satake input `satake x` gives the eigenvalues $c(g)$ of the double
cosets $K^V g K^V$, with $K^V$ of mass one. Only values on
$M(\mathbb A_F^V)$ matter. `SphericalEigenvalues` requires finite
transversals and a bi-invariant spherical function $\phi$ with
$\phi(1)=1$ and

$$
 \sum_{a\in K^V h K^V/K^V}\phi(ga)=c(h)\phi(g).
$$

`satake_classes` identifies equality of away characters with conjugacy of
the representatives. `Invariant` uses $c(\theta g)=\omega(g)c(g)$ in
the `TwistCovariant` convention. The model supplies the allowed set of
infinitesimal characters of the actual enveloping algebra. In X.5.1 these
satisfy $\theta(\nu)=\nu+d\omega$ and the trivial restriction on the Lie
algebra of $A_{\widetilde M}$.

`Occurs` requires invariance and a permitted $\nu$ for which `Label.parts`
is nonempty on `B.action` or on `P.ρP` for a proper Levi with a regular
class. These are the isotypic selections of the normalized discrete term
before a height shift. In particular they test the double coset sums on
fixed vectors. This is occurrence in a summand of $\rho_{t\text{-disc},\omega}$.
The scalar determinant and Weyl weights in X.5.1 enter the trace and are
irrelevant to this occurrence condition.

## Endoscopic step

`SphericalTransfer M N` uses an elliptic `EndoscopicDatum` with extension
$\mathcal M'\subset{}^LM$. The source `N` is an untwisted quasi-split
realization, possibly auxiliary. The auxiliary map is an embedding
$\mathcal M'\hookrightarrow{}^LN$ over `W`. `Matches` requires a common
lift of both Frobenius representatives at every place. Thus in the
auxiliary case the source family lies in the image of this embedding,
which imposes the prescribed central restriction in Satake coordinates.
When $M$ is quasi-split, the pinned dual twist acts trivially and
$\omega=1$, `proper` excludes $\widehat M'=\widehat M$.

`QuasiAutomorphic` is the inductive closure of `Occurs` under changes of
representatives and these transfers, subject to relevance and
unramifiedness at every place outside `V`. The family of models is fixed
throughout the induction. To apply this definition to the full collection
of MW characters one takes all the required auxiliary realizations.

## Continuation

An `AdjointTest` specifies an ambient dual group, normalized by the dual
twist and the Levi L-group, and a surjective character of `twistFixed R`.
Use the extended central weights of p. 1175. For a chosen family `D` of
such tests, `Compatible` requires the endoscopic cocycle to centralize
the ambient group and the nonzero intersections

$$
 \widehat{\mathfrak g}[\alpha]\cap
 \ker(\operatorname{Ad}(\widetilde s_{M'}z)-1)
$$

to be identified with tests at the source, equivariantly for
$\mathcal M'$. These are the centralizers on p. 1177 in compatible matrix
coordinates. `Identifies` states intertwining on vectors using the actual
auxiliary embedding. It makes no assumption about equality of L-functions.

`AdjointTest.HasL` requires preservation of the weight space, and a
meromorphic continuation of

$$
 \prod_{v\notin V}\det(1-q_v^{-s}\operatorname{Ad}(x_v)
       \mid\widehat{\mathfrak g}[\alpha])^{-1},
 \qquad q_v=\operatorname{Norm}(\mathfrak p_v),
$$

with the nonvanishing and convergence conditions of `HasPartialL` in a
right half-plane. The statement assumes `HasL` for `Occurs` and concludes
it for `QuasiAutomorphic`, for all the tests in `D`.

The input on automorphic continuation is the analytic result invoked in
X.4.1, p. 1176. The Trace Formula programme supplies the discrete spectral
realizations and admissible labels of X.5.1. The identification of the
Satake coordinates, the dual and adelic realizations, the relevant
unramified auxiliary data, and the compatible centralizer identifications
of X.4.1 are inputs from unramified representation theory and endoscopy.
The Endoscopy programme treats the underlying endoscopic data and transfer.
The statement is conditional on these inputs and does not classify the
models or assert unitarity of local transfers.
