# Principal character in coordinates on a packet table

`Langlands.Endoscopy.Generic.PrincipalRealizationStatement` identifies the
twisted character used in `PrincipalTests.Realizes` for a local packet table.
The application is to the generic tempered lift in the singleton case of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, §1.4, p. 18, §1.6, pp. 21–23,
and the proof of Corollary D.1.3, p. 180. This is a transport lemma derived
from the normalization equations. The general formulation allows any subgroup
character with a nonzero functional fixed by the transported operator.

Let $B$ be the table, $D$ its transfers and $x$ a key. Use a topological
group isomorphism $\alpha$ from $G$ to the group in the twisted chart of
$D(x)$, and one $\beta$ from $H$ to the identity subgroup of the classical
group at $x$. `tableConnectedTest` transports a test on $H$ along $\beta$
and extends it by zero to the full classical group. `tablePrincipalTests`
uses this map and sends a test $f$ on $G$ to $f\circ\alpha^{-1}$.
Consequently the matching relation is the given principal matching of $D$.

Suppose $\alpha$ carries the chosen Haar measure to the table measure and
intertwines an involution $\theta$ with the table twist. Let $e$ identify
an irreducible admissible representation $\pi$ of $G$ with the pullback of
the given representation. Write $T$ for its specified table extension.
Assume that $\ell$ is a nonzero equivariant functional on $\pi$ with
$\ell(e^{-1}Tev)=\ell(v)$. Then there exists an involutive twisted
extension $A$ of $\pi$ satisfying $eA=Te$ and $\ell A=\ell$. For every
$\beta$ the table's extended character on the transported $f$ equals
the distribution of $\pi(f)A$ evaluated by finite-rank trace.

In the tempered setting the hypothesis concerns the actual irreducible
representation. If the normalization is first made on an inducing module,
its compatibility on the quotient must be supplied separately. This result
does not assert the principal endoscopic character identity, construct
matches, or identify the connected packet distribution.
