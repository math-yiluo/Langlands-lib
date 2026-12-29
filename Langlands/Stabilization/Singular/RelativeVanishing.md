# Spherical vanishing from a relatively regular torus match

`RelativeVanishingStatement` formulates a common rational torus case of Kottwitz (1986), §§7.4–7.5, p. 387, with the weight of §5.6, pp. 380–381, and the geometric root criterion of §3.1, p. 378. The input to the match is a fixed representative in the dual centre of the matching group.

Let $F$ be a nonarchimedean local field of characteristic zero with its valuation and topology, $L$ its algebraic closure and $\Gamma=\operatorname{Gal}(L/F)$. Suppose $G$ is connected reductive over $F$ with simply connected derived group and $N$ is a reductive integral model over $\mathcal O_F$. Write $K=N(\mathcal O_F)$ in $G(F)$. The statement asks for Galois pinning data on $G_L$ with rational chamber and a compatible `LiePinnedModel` for $N$.

For every maximal $F$-torus $i:T\to G$ and $t\in T(F)$ it asserts that $x=i(t)$ is semisimple, its full centralizer $I$ is connected reductive, and $i$ lifts to a maximal torus $a:T\to I$. Now let $H$ be quasi-split reductive over $F$, let $j:T\to H$ be a maximal torus, and let $z\in Z(\widehat H)^\Gamma$. Here the fixed dual centre consists of invariant complex characters of the algebraic fundamental group with its natural Galois action. Put $s=j^*z$ on $X_*(T_L)$. Assume both of the following.

* On the common geometric lattices the pairs of $H$ are precisely the pairs $(\alpha,\alpha^\vee)$ of $G$ with $s(\alpha^\vee)=1$.
* The point is geometrically relatively regular. No root of $G_L$ outside $H_L$ takes value one at $t$.

The conclusion asserts semisimplicity of $j(t)$ and existence of a unique $\kappa\in Z(\widehat I)^\Gamma$ with $a^*\kappa=s$. On every $u\in H^1(F,T)$ the singular pairing of $\kappa$ with $a_*u$ equals the descended Tate pairing of $s$ with $u$.

If $H$ fails `Conventions.groupUnramified`, `HasModelCancellation` requires finiteness of the rational classes in the geometric class of $x$, existence of representatives, uniqueness of the singular weight $W$, and an $F$-automorphism of $G$ induced geometrically by the pinned torus and preserving $K$. For any complex $K$-bi-invariant function $f$ and system of representatives $y_c$, the required vanishing is

$$\sum_c W(c)\, e(G_{y_c})\,O_{y_c}(f)=0.$$

Here the topology is the rational point topology. `VanishesWithTransport` quantifies over Borel structures, a regular two-sided Haar measure on $G(F)$, regular two-sided centralizer Haar measures and compatible quotient measures on left quotients. The centralizer measures must correspond under this automorphism followed by rational conjugation between representatives. Integrals are Lean's total Bochner integrals. The assertion concerns cancellation and makes no independent integrability claim. It uses the specified rational match and fixed representative, without a claim that every endoscopic datum has been put in this form.
