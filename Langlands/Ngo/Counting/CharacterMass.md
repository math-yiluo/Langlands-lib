# The local mass with a Galois character

`CharacterMassStatement` gives the point and measure calculation of Ngô, *Le lemme fondamental pour les algèbres de Lie* (2010), Proposition 8.2.5 and Lemma 8.2.6, printed pp. 144–146. It uses the comparison of Lemma 8.2.4 (p. 143) as a hypothesis. The weights use §8.1, the transporter of §1.5.1 (p. 14) and the orbital integral of §1.7 (p. 16). Scalars for the mass formula are complex.

Let $x$ be rational for a compatible action of $\Gamma$ on $B$ and its space $X$, with locally constant orbit maps on $B$ and finitely many rational classes in $Bx$. Write $F=B^\Gamma$ and identify $B_x$ equivariantly with a commutative group $H$ by $\alpha$. Assume inertia triviality for cocycles in $H$ as in `TrivialOnInertia`. Use a loop group $G$ with Frobenius $\sigma$ acting on $Y$ with compatible Frobenius $\theta$. The comparison consists of the following data.

* $E:F\simeq G^\sigma$ and $f:X^\Gamma\simeq Y^\theta$ identify the rational actions. Write $y=f(x)$. Rational points mapping into $Gy$ lie in $Bx$. The map $J:B^I\to G$ intertwines the given Frobenius lift with $\sigma$, agrees with $E$ on $F$ and detects transport from $x$ to rational points.
* The subgroups $K\subset F$, $L\subset G$ and integral loci $U\subset X$, $V\subset Y$ correspond on rational points. The group $L$ preserves $V$, is stable under $\sigma$ and satisfies the Lang equation. The map $\varphi:G_y\to P$ onto a commutative group with automorphism $s$ respects Frobenius and its kernel satisfies the Lang equation. The $P$-space $M$ with Frobenius $\tau$ identifies compatibly with the cosets $gL$ such that $g^{-1}y\in V$. The twisted groupoid has finite skeleton.
* The identification $b:R\simeq G_y$ with a commutative group and the map $j:H^I\to R$ agree with $J$ via $\alpha$. The isomorphism $e:H^1_{\rm lc}(\Gamma,H)\simeq (P_s)_{\rm tors}$ satisfies `IsFrobeniusComparison` for $j$ and $\varphi b$. Here $P_s$ denotes coinvariants. Assume a Frobenius-compatible quotient of $P$ onto a finitely generated commutative group with the Lang equation on the kernel, as in `CoinvariantExtensionStatement`.
* Give $F$ and $T=(G^\sigma)_y$ Haar measures $dg,dt$ with $dt$ right invariant. Assume $K$ and $N=\ker(\varphi|_T)$ compact open and $dg(K)=1$. The orbital family has quotient measures normalized by these measures as in `IsNormalized`, using the restriction of $E^{-1}$ to $T$.

Then the twisted groupoid is finite in the sense of `GroupoidCardinality.IsFinite`. There is an isomorphism-invariant class $\mathrm{cl}(z)$ in $(P_s)_{\rm tors}$ whose underlying element is the image of the twist of $z$ in $P_s$. Every such value is $e(\alpha_* k)$ for some $k$ in the kernel of $H^1_{\rm lc}(\Gamma,B_x)\to H^1_{\rm lc}(\Gamma,B)$. For every character $\kappa$ of $H^1_{\rm lc}(\Gamma,H)$ one has
$$
\sum_{[z]}\frac{\kappa(e^{-1}(\mathrm{cl}(z)))}{|\operatorname{Aut}(z)|}
= dt(N)\,O^{\kappa\circ\alpha_*}_{x}(\mathbf 1_U).
$$
The convention $g^{-1}\sigma(g)$ on the loop side matches the transporter invariant without inverting the character. The statement abstracts the fixed-point, integral model and measure hypotheses needed for this calculation. Verifying them for a particular regular centralizer is a separate geometric step.
