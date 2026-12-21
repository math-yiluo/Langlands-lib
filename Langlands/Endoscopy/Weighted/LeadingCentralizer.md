# Compatible apartments for the leading centralizer

`LeadingCentralizerStatement` isolates the choice of centralizers and orbit measures used before formula (13) of Waldspurger, *Endoscopie et changement de caractéristique. Intégrales orbitales pondérées*, §6.9, pp. 1805–1806. It uses the leading toral decomposition and discriminant comparison of *Endoscopie et changement de caractéristique* (preprint), §5, pp. 48–51. The simultaneous choice of charts packages the compatibility needed for subsequent position and height comparisons.

Use two inherited models of a Levi $M$ in $G$, with respective sets of absolute roots $S\subseteq R$, common residue field $k$, transport $t$, words and invariant metric. Assume the Waldspurger bound for a rank bound on the character lattice and admissibility of the common special base at depth zero. The two rational Levi pairs $z,x$ have paired geometric transporters to their orbit tori and common leading reduction $Z$ at depth $d$, as in `LeadingInput`. Assume $T=\operatorname{remainingRoots}(R,Z)$ is strictly contained in $R$.

The assertion supplies `Centralized` data for the two fields. The groups $H=G_z$ with Levi $M_z$ have common transport $u$ on $T$ preserving the metric and a common admissible special base at depth zero. The changes in $M_z$ from its new chart to the orbit torus are paired. There are also paired changes $g$ in the original Levis, inducing a common transport $s$ on $R$ restricting to $u$. For each tame operator the new action on characters composed with the inverse of the old action lies in the Weyl group of $S$. This records the effect of changing the chart inside $M$.

`Inherited.Centralized.Aligned` gives the following properties separately in each field. The ambient chart changed by the image of $g$ realizes $s$ and restricts along $j:H\to G$ to the chosen chart of $H$. The original Levi chart contains a maximal split torus. In the changed ambient chart the leading vector is toral and the total vector satisfies `LeadingOrbit`, allowing conjugation by a geometric element of $H$. The lift of the leading vector in the Lie algebra of $H$ is fixed by $H(F)$ and reduces to $(Z,0)$ at depth $d$ at every position in its chart.

Write $b$ for the image in the Lie algebra of $H$ of the residual Levi vector, and $X$ for the image in the Lie algebra of $G$ of $z+x$. The stabilizer of $X$ is the image under $j$ of that of $b$. Their normalized Haar measures have identical pushforwards to $G(F)$. The square-root discriminants satisfy

$$
 D_G(X)^{1/2}= (\#k)^{-d\,\#(R\setminus T)/2}D_H(b)^{1/2}.
$$

The measure identity uses the largest compact subgroups of the stabilizers for normalization. The factor in the discriminant comes from the valuation $d$ of each lost root.
