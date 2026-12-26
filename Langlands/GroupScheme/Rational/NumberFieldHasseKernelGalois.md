# Galois classes of everywhere locally trivial torsor classes

Let $F$ be a number field with algebraic closure $\bar F$, put
$\Gamma=\operatorname{Gal}(\bar F/F)$, and let $G$ be a smooth affine group over $F$.
The pointed set `NumberFieldHasseKernel F G` of
[NumberFieldHasseKernel](NumberFieldHasseKernel.md) is $\ker^1(F,G)$ in the torsor model:
classes of cocycles on the cover $\operatorname{Spec}\bar F\to\operatorname{Spec}F$ that
become trivial over every completion of $F$. This module defines the passage to Galois
cohomology on these classes and states that it is a bijection onto the classes that are
locally trivial in the Galois sense:
$$
\ker^1(F,G)\;\xrightarrow{\ \sim\ }\;
\ker\Bigl(H^1(\Gamma,G(\bar F))\longrightarrow\prod_{v}H^1(\Gamma_v,G(\bar F_v))\Bigr),
$$
where $v$ runs over the finite and the real places, and $H^1$ is taken with locally constant
cocycles.

## Definitions

- `GeometricPoints G` is the group of points of $G$ with coefficients in $\bar F$, with the
  action of $\Gamma$ on coefficients (`GaloisPoint.coefficientAction`).
- `ClosurePoints G L` is the group of points with coefficients in an algebraic closure
  $\bar L$ of an extension $L$ of $F$. The instance `closurePointsAction` lets
  $\operatorname{Gal}(\bar L/L)$ act through its automorphisms over $F$, as for
  `LocalPoints` in `Langlands.Stabilization.Elliptic.AdelicTorusLocalization`.
- `galoisClass` sends the class of a cocycle $\xi$ to the class in
  `TwistedConjugacy.H1` of its values $\sigma\mapsto\xi(1,\sigma)$ at the automorphisms of
  $\bar F$ (`TwistedConjugacy.schemeClasses`). Cohomologous cocycles have cohomologous
  values, so the map is well defined. The values satisfy
  $c(\sigma\tau)=c(\sigma)\,\sigma(c(\tau))$, and coboundaries are
  $x\,\sigma(x)^{-1}$.
- `IsLocallyTrivialAt G L j z` says, for an $F$-embedding $j:\bar F\to\bar L$, that the
  restriction of the cocycle $z$ along the decomposition map
  $d_j:\operatorname{Gal}(\bar L/L)\to\Gamma$ (`decompositionMonoidHom`) and pushed forward
  by $j$ is a coboundary: $j(z(d_j\sigma))=x\,\sigma(x)^{-1}$ for one point $x$ over $\bar L$
  and every $\sigma$.
- `GaloisKernel G` is the set of classes having a locally constant representative $z$
  that is locally trivial in this sense at every finite place $v$, with
  $L=F_v$ and the standard embedding `(PlaceEmbeddings.standard F).finite v`, and at every
  real place $w$, with $L=F_w$ and `(PlaceEmbeddings.standard F).infinite w`. These are
  the completions and embeddings used by `GaloisCohomology.absoluteSha`.

## The statement

`NumberFieldHasseKernelGaloisStatement` asserts, for every number field $F$ and every group
scheme $G$ over $F$ whose structure map is affine and smooth, that `galoisClass G` is
injective and that its range is exactly `GaloisKernel G`.

Complex places do not occur in `GaloisKernel`: over an algebraically closed completion
every torsor under a smooth group has a rational point, so the condition at a complex place
holds for every class. The torsor model, on the other hand, imposes triviality at every
place of `Langlands.Global.Place F`, complex places included.

## Mathematical origin

For a smooth algebraic group $G$ over a field $k$ with separable closure $k_s$, Milne,
*Algebraic Groups* (2017), Proposition 3.50, p. 80, identifies the isomorphism classes of
$G$-torsors over $k$ with $H^1(k,G)$, continuous cohomology of
$\operatorname{Gal}(k_s/k)$ with values in $G(k_s)$: a torsor $S$ has a point
$s\in S(k_s)$, and $\sigma s=s\,a_\sigma$ defines the cocycle. The cocycles of the torsor
model on $\operatorname{Spec}\bar F$ are descent data for torsors, and evaluating them at
$(1,\sigma)$ gives such a crossed homomorphism. Applying the same identification over
each completion $F_v$, with the cover pulled back to $F_v$ and refined to
$\operatorname{Spec}\bar F_v$ by the embedding $j_v$, identifies local triviality of the
torsor with local triviality of the Galois class. This gives the statement; it is a
derived combination of Proposition 3.50 over $F$ and over the completions, in the
coordinates of the Library's torsor model.

## Sources

- J. S. Milne, *Algebraic Groups* (2017), Proposition 3.50 and its proof, printed p. 80
  (PDF p. 96). `milne-2017-algebraic-groups`, SHA-256
  `899b0f44f3c3ccfbaf5ed1cf9c180be7a8016b1c0e9709ca0c206304e5bd1cd0`.
- J.-P. Serre, *Galois Cohomology* (1997), Chapter I, §5.1, printed p. 45 (PDF p. 53):
  the nonabelian $H^1$ of a profinite group, with continuous cocycles satisfying
  $a_{st}=a_s\,{}^s a_t$ and cohomology $a'_s=b^{-1}a_s\,{}^s b$; §5.2, Proposition 33,
  printed p. 47 (PDF p. 55): principal homogeneous spaces correspond to $H^1$.
  `serre-1997-galois-cohomology`, SHA-256
  `343aafc5fe7ebb6605effc6f6e09338f622bb977325e8cdd166152cbd6eb7cf2`.
