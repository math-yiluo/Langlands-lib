# Direct ordinary diagrams with a projected Kostant target

`Langlands.Endoscopy.Tempered.KostantRowDiagramStatement` supplies the
diagram and Lie algebra lift used together in `KostantCoverIncidentStatement`.
This is a derived step in applying the splitting calculation of AGIKMS,
Appendix D.3, Lemma D.3.1, to the orbit comparison (‡) in D.5, p. 190.
It combines the description of ordinary images by matched torus charts
with `KostantCoverLiftStatement`.

Take a nonarchimedean local field $F$ of characteristic zero and an
algebraic closure $K$ of characteristic zero, both in `Type 0`. For
$G,H$ affine and locally of finite type over $F$, use an ordinary context
$C$ with both ambient groups $G$ and endoscopic group $H$. Suppose

* the data $E$ satisfy `OrdinaryGeometry C E`,
* the twist acts identically on $G(K)$,
* the pinned cocharacter isomorphism preserves coroots with their
  corresponding roots in the sense of `C.CarriesRoots`, and
* some pair $(y_0,x_0)$ satisfies the image relation of $E$.

Let $y$ be any row of $E$. Fix any rational splitting $Q$ on the
simply connected derived cover $M$ of $G$ specified by $C$. Then there
are an image $x$ of $y$, a diagram $D$ at $(y,x)$ with target $x$ and
lift $1$, and a `FactorChoice D`. There are also a regular Cartan
parameter $z$ for $Q$ and a rational vector $Y$ of the Lie algebra of
$M$ whose base change is a Kostant value for $z$. The group scheme $G$
centralizes $x-f(Y)$, where $f$ is the differential of $M\to G$.

The factor choice uses the original context $C$. The auxiliary splitting
$Q$ determines the Kostant section. The statement imposes no equality
between the two splittings and makes no claim about the value of the
first factor for arbitrary $Q$.
