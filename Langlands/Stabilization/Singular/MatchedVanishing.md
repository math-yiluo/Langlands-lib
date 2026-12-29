# Signed vanishing for a ramified endoscopic group at a common elliptic torus

`MatchedVanishingStatement` gives the local cancellation in Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §§7.4–7.5, pp. 387–389, under an explicit hypothesis on a common torus. The argument applies to singular semisimple points as well as regular ones.

Let $F$ be a nonarchimedean local field of characteristic zero with its valuation and topology, $L$ its algebraic closure, and $G$ connected reductive with simply connected derived group. Fix a reductive integral model $N$ over the valuation ring and write $K=N(\mathcal O_F)$ in $G(F)$. There is a choice of Galois pinning data over $L$ with rational chamber and an integral realization `LiePinnedModel` for $N$ that works for every semisimple $x\in G(F)$.

The full centralizer $I=G_x$ is connected reductive and admits an elliptic maximal torus. Every such $a:T\hookrightarrow I$ gives a maximal torus in $G$ containing $x$. Let $\kappa$ be an invariant complex dual point of the algebraic fundamental group of $I$, and let $s$ be its restriction to $X_*(T_L)$. Let $H$ be quasi-split over $F$ and ramified, meaning that `Conventions.groupUnramified` fails. Suppose there exists a maximal torus embedding $T\hookrightarrow H$ over $F$ whose geometric root and coroot pairs are exactly the pairs for $T\hookrightarrow G$ satisfying $s(\alpha^\vee)=1$. One such elliptic torus of $I$ suffices.

Then `HasModelCancellation` holds. There are finitely many rational classes in the geometric class, representatives exist, and there is a unique singular weight $W$ for $\kappa$. An $F$-automorphism preserving $K$ and induced geometrically by conjugation by a point of the pinned torus gives
$$
 \sum_c W(c)\, e(G_{y_c})\, O_{y_c}(f)=0
$$
for every complex bi-$K$-invariant function and every family of representatives $y_c$. Here $O$ uses the integral convention of `ConjugacyMeasures.integral`. The assertion uses Borel measures, a common regular bi-invariant Haar measure on $G(F)$, regular bi-invariant centralizer Haar measures and compatible quotient measures. The centralizer measures must correspond under the automorphism followed by rational conjugacy, as specified by `VanishesWithTransport`. This statement gives the cancellation under these measure and torus hypotheses. It leaves the construction of the common torus from a general endoscopic match separate.
