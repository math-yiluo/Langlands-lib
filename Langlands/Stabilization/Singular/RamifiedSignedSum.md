# Ramified vanishing at the local parameter class

`RamifiedSignedSumStatement` formulates the signed sum in Kottwitz (1986), §§7.4–7.5, pp. 387–389, for a common rational torus match. It uses relative regularity from §3.1, p. 378, the component cokernel from §4.6, p. 379, and the weighted orbital sum from §5.6, pp. 380–381.

Let $F$ be a nonarchimedean local field of characteristic zero with its valuation and topology, $L$ an algebraic closure and $\Gamma$ its Galois group over $F$. Let $G$ be connected reductive over $F$ with simply connected derived group and $N$ a reductive integral model. Write $K=N(\mathcal O_F)$. Let $i:T\to G$ and $j:T\to H$ be maximal torus embeddings over $F$, where $H$ is quasi-split reductive and fails `Conventions.groupUnramified`.

Take $s:X_*(T_L)\to\mathbb C^\times$ invariant under the natural $\Gamma$-action. Assume the geometric pairs of $H$ are exactly the pairs of $G$ with $s(\alpha^\vee)=1$. For $t\in T(F)$ assume every root of $G_L$ outside $H_L$ has value different from one at $t$. Put $x=i(t)$.

The statement asserts finiteness of the rational classes in the geometric conjugacy class of $x$ and existence of representatives. It asks for connected reductivity of the full centralizer $I$ and a lift $a:T\to I$ of $i$ as a maximal torus. For $R=\pi_0(Z(\widehat I)^\Gamma)/\operatorname{im} Z(\widehat G)^\Gamma$, with components in the complex topology, it asserts the existence of a unique class $r$ satisfying `RepresentsTorusParameter`. This means that some fixed representative $\kappa$ of $r$ satisfies

$$a^*\kappa=s\cdot i^*z\qquad\text{for some }z\in Z(\widehat G)^\Gamma.$$

The statement asks for a geometrically inner $F$-automorphism $u$ of $G$ preserving $K$ such that `localSignedSum` at $r$ is zero for every complex $K$-bi-invariant function. Use the rational point topology, a Borel structure, a regular two-sided Haar measure on $G(F)$ and representatives $y_c$ compatible with the transporter classes. Each `ConjugacyMeasures` supplies a regular two-sided Haar measure on the centralizer and a compatible left quotient measure. Whenever $y_d=g u(y_c)g^{-1}$, the centralizer measures must correspond by the topological group isomorphism $b\mapsto g u(b)g^{-1}$. The formula uses total integrals. It concerns matches with the specified invariant torus character and measure compatibility.
