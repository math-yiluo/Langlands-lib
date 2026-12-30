# Twisted characters of permuted summands

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, III.2.4, pp. 329–332, use the multiplicity in (3) after identifying the copies in (4), and discard nonfixed components in (6) and (7). `TwistBlocksStatement` isolates these trace arguments in the language of integrated actions.

Take a locally compact Hausdorff totally disconnected group \(G\) with its Borel measurable structure and a Haar measure \(\mu\). Let \(\pi\) be an admissible complex representation and let \(U\) be a linear automorphism satisfying \(U\pi(g)=\pi(\theta(g))U\) for a group automorphism \(\theta\). `TwistBlocks` consists of a finite direct sum decomposition into admissible representations \(\pi_i\), given by equivariant inclusions \(a_i\) and projections \(b_i\), and a permutation \(\sigma\) such that \(U\) takes summand \(i\) into summand \(\sigma(i)\). The summands may be reducible and infinite dimensional.

For each fixed index \(i\), \(U_i=b_iUa_i\) is bijective and intertwines \(\pi_i\) with its twist by \(\theta\). For every Schwartz–Bruhat test \(f\),
\[
  \operatorname{tr}(\pi(f) U)=
  \sum_{\sigma(i)=i}\operatorname{tr}(\pi_i(f) U_i).
\]
If all the fixed summands contribute the same distribution \(\delta\), the result is their number times \(\delta\). This includes the zero character when there are no fixed indices. The decomposition and the action on its summands are hypotheses. The construction by parabolic induction and the ellipticity criteria for fixed summands are separate issues.
