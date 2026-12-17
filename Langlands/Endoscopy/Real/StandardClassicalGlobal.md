# The global argument for the standard discrete transfer scalar

`Langlands.Endoscopy.Real.AMR` separates two conditional statements. `LargeStatement` uses one comparison over $\mathbb Q$ at a sufficiently large infinitesimal character. `DescentStatement` uses that result at the auxiliary places of a second comparison, with an arbitrary discrete parameter at one real place. These are the scalar arguments of AMR, Corollary A.4 and Theorem A.5, for the simple standard case cited by AGIKMS on p. 199. The module states both reductions. It proves the reciprocal convention and checks a conditional specialization with two real places.

The hypotheses are expressed **at the level of traces**. They do not construct a number field, a global representation or a transfer. The analytical and arithmetic inputs needed to realize the trace data are described below. In particular, the existence of the trace data in a specific case has to be justified independently of the character identity one wants to establish.

## Which scalar to compute

Take the quasi-split real symplectic or special orthogonal group with discrete series, the standard embedding (trivial quadratic choice for the symplectic group) and a discrete parameter with twisted discrete standard image as in AMR pp. 1089–1092. Use the Whittaker extension on the GL side. The classical sum runs over the discrete series of the packet, adjoining the outer conjugate packet when distinct for even SO. `LocalFormPair` puts the twisted form $N$ and the stable form $S$ on a common space of matching tests. For a linear transfer $T$ use `LocalFormPair.ofTransfer N S₀ T`, so $S=S_0\circ T$. On a space of matching pairs use the two projections. Orbital matching is an input to this construction.

AMR (A.1) gives $N=zS$ and Lemma A.1 gives $|z|=1$. In (A.2) the equation is $tN=S$ when the stable combination and transfer conventions agree. `reciprocal` substitutes the first equation into the second, evaluates at a test with $S(x)\ne0$ and cancels $S(x)$ to obtain $t=z^{-1}$. The inverse printed at the top of p. 1102 therefore needs care. With (A.1) the twisted value at a chosen test is $zS(x)$, or $t^{-1}S(x)$ in (A.2) notation. Even for $S(x)=1$ this gives $z$ in (A.1) notation.

Keep $r=S(x)>0$ in the calculation. For a sum of pseudo-coefficients dual to the individual member traces, the unweighted packet sum evaluates to the number of members when the two index sets coincide. An average giving $r=1$ also rescales each individual trace. For even SO the grouping must agree on both sides of that count. A fixed packet is taken once. The isometry factors of AMR p. 1089 concern the elliptic norm calculation for Lemma A.1. They supply no extra multiplier in (A.1).

## One restricted comparison

In `Comparison P A S`, $P$ is the pair at $u$, the distinguished real place. The other real places have indices $a\in A$ and the retained finite places have indices $s\in S$. Write $x,y_a$ for the fixed real tests and $f=(f_s)$ for the variable finite tests. The finite type `I` indexes the isolated classical automorphic classes $\pi$, with multiplicity $m_\pi$. The numbers $p_{\pi,u},p_{\pi,a}$ in `atTarget` and `atAuxiliary` are individual traces on **chosen classical representatives** of the real transfers. Individual traces need not descend to the stable orbital quotient. For a finite place one can use matching pairs to evaluate `atFinite` on the classical representative.

`Comparison.Inputs` requires a nonempty spectrum, positive integral multiplicities, a positive rational $i(G)$ and the following equations for every $f$. Here $L$ is `twistedTrace`, $R_\pi$ is `ordinaryTrace` and $p_{\pi,s}$ is `atFinite`.

$$
\begin{aligned}
 L(f)&=i(G)\sum_{\pi\in I}m_\pi R_\pi(f),\\
 L(f)&=N_u(x)\prod_a N_a(y_a)\prod_s N_s(f_s),\\
 R_\pi(f)&=p_{\pi,u}\prod_a p_{\pi,a}\prod_s p_{\pi,s}(f_s).
\end{aligned}
$$

These are respectively `Stabilization`, `TwistedProduct` and `OrdinaryProduct`. The first is the isolated comparison of Theorem A.3 and (A.4), pp. 1098–1101, or its A.7 analogue. The products require normalized spherical tests of value one at every omitted place. They include identification of the global twisted action with the tensor product of the local Whittaker actions, with no residual phase. In particular one cannot define $L$ by taking the product of the desired local stable identities.

`classical_finite` and `twisted_finite` identify $p_{\pi,s}$ and $N_s$ separately with the finite stable form $S_s$. `nonzero_finite` supplies a test with $S_s(f_s)\ne0$ at each place, on the available matching space. Choose them simultaneously and cancel their product. `PositiveTests` gives $r_u=S_u(x)>0$ and $r_a=S_a(y_a)>0$. `RealContributions` requires $q_\pi=p_{\pi,u}\prod_a p_{\pi,a}$ to be real and nonnegative for every retained class. Once the auxiliary identities hold, the remaining equation is

$$
 z r_u\prod_a r_a=i(G)\sum_{\pi\in I}m_\pi q_\pi.
$$

The right side is nonnegative real, so $z$ is nonnegative real. Its absolute value is one, forcing $z=1$. In the first comparison the auxiliary product is empty. In the second each auxiliary place uses the first comparison, potentially with a different parameter and scalar. The Lean `example` takes `LargeStatement` and `DescentStatement` as hypotheses and constructs `GeneralInputs` with a single auxiliary place. It extracts both scalars and rewrites the distinguished proportionality to give equality of the two fields.

## Realizing the inputs of A.6

`LargeInputs P` asks for one such comparison with no other real places. The finite indices are `Option (Fin (n + 1))`. The distinguished `none` stands for $v_0$, and at least one Steinberg place remains. This describes the output needed at a weight in the large range. The following ingredients are needed to supply that output for sufficiently large weights.

1. **Tests and center.** Work over $\mathbb Q$ and choose integral $m\nu$ tending to infinity away from the walls, as on pp. 1096–1098. Use a stable cuspidal sum of pseudo-coefficients, with vanishing nonsemisimple orbital integrals, and a corresponding cuspidal twisted test isolating this datum. Take $V$ containing infinity, all ramified and exceptional places including small residual characteristics, with the twisted fundamental lemma outside $V$. At a split $v_0$ choose a unitary supercuspidal $\omega$ of the $\mathrm{GL}_n$ Levi such that no unramified twist is self-dual. Use Paley–Wiener localization to that family and a test nonzero at the identity. Match the restriction of $\omega$ to the scalar center with the real central character so the product is trivial on the rational center. Check this for the actual weights used. When the center is $\{\pm1\}$, the inverse character equals the character. One must justify any constancy in $m$ used to keep $\omega$ fixed. For a torus, central compatibility and the availability of the global argument require their own check.
2. **Finite identities.** At $v_0$ use AMR A.5, pp. 1095–1096. The normalized induction of $\omega\mu_0$ corresponds to $\omega\mu_0\times\omega^\vee\mu_0^{-1}$, inserting a middle trivial character for $N=2n+1$. This requires compatibility with constant terms and the Whittaker action, with the two parabolics in even SO tested on outer-invariant transfers. At the remaining finite places of $V$ use Steinberg pseudo-coefficients and Lemma A.2. Its twisted representation on p. 1093 is $\mathrm{St}(N)$ except for even SO, where it is $\mathrm{St}(N-1)\times\eta_G$ for the discriminant character. For $N=2n$ the expression $\mathrm{St}(2n)\times\eta_v$ on p. 1100 would have degree $2n+1$. Use the degree in Lemma A.2. These special finite comparisons must be available independently of the real conclusion.
3. **Global nonvanishing.** The two cuspidal places allow the simple geometric formula. Use twisted stabilization and vanishing for the other data, the stable cuspidal test killing proper endoscopy, and the large-weight orbital integral estimates. The central terms must survive summation, using the center condition and nonzero values at the identity. This is the argument for a nonzero spectral contribution on p. 1099.
4. **Spectral isolation.** Separate the spherical character $c^V$ and its transfer, apply strong multiplicity one on GL, and identify the twisted discrete contribution and its local factors. AMR pp. 1100–1101 use the large regular infinitesimal character to isolate the twisted elliptic component at infinity and exclude unwanted residual terms. They also use self-duality and the central character at $v_0$, and independence of characters with the finite transfer formulas to isolate the classical constituents. The comparison needs the ordinary positive multiplicities after removal of the proper parabolic terms. On the isolated discrete series the pseudo-coefficient evaluations give the required real signs. Retain the coefficient $i(G)$ of (A.4) throughout.

## Passing to A.7

`GeneralInputs P` takes at least one further real place and a finite list of Steinberg places, without a distinguished finite induction place. Use a number field with the required real places, for example a totally real field of degree at least two, and a compatible global quasi-split form. Fix the packet at $u$. At the other real places take sufficiently large regular weights, choosing the central characters so the full product is trivial on the rational center. Supply `LargeInputs` and the (A.1) and Lemma A.1 hypotheses there. The place counts in Lean only label the finite products. The existence of global choices with these localizations, center restrictions and simultaneous growth conditions remains an input.

AMR p. 1102 invokes the preceding argument again. In this application one needs the corresponding nonvanishing, isolation, factorization, positivity and restricted stabilization with the test at $u$ **fixed**. In particular one must identify the twisted local component at $u$ and justify `RealContributions` there. Positivity of $m_\pi$ alone says nothing about the sign of an individual trace on a pseudo-coefficient. The large-weight argument at an auxiliary place does not by itself show that every contributing component at $u$ is a discrete series. These requirements are explicit in the conditional comparison.

For both stages use compatible Haar and centralizer quotient measures, the signed inverse transpose on GL and the convention $g^{-1}\delta\theta(g)$. Match the local Whittaker data with the chosen global pinning and additive character, using trace to the base field where applicable. For the AGIKMS application compare the geometric factors with the Artin normalization of Appendix F.7, p. 212. Any changes of measures, transfer factors or extension operators must be accounted for before using the displayed trace equations. The module assumes their compatibility and proves no comparison of conventions between sources.

## Sources

* AMR, Arancibia–Mœglin–Renard, *Paquets d’Arthur des groupes classiques et unitaires*, Toulouse 27 (2018), Appendix A, pp. 1089–1102, especially (A.1), (A.2), Lemma A.2, §§A.5–A.7, (A.4), Corollary A.4 and Theorem A.5. `arancibia-moeglin-renard-2018-paquets`, SHA-256 `bcfeb179c68178b3dc107558cf6ee46535bda814f6eaf86928e5df0a90d3c296`.
* AGIKMS, Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Appendix E.2–3, pp. 197–199 and Appendix F.7, p. 212. `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
