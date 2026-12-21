# Matching moves into a conjugate apartment

`FacetAcrossStatement` uses two ambient charts with the same transport $t$ and common word normalization under the Waldspurger prime bound on the character rank. Each has a restricted chart for the same root subsystem. The images of a pair of geometric transporters in the subgroups give new ambient charts with common transport $s$. Write $g$ for the image of the first transporter. Let $v$ be admissible at depth $d$ for $t$ and $w$ admissible at $d$ for $s$.

Suppose some rational element carries the first position to the second in the first field in the sense of `Chart.CarriesTo`. Then moves can be chosen in **both** fields so that the inverse adjoint actions induce the same additive isomorphism

$$
 \operatorname{gr}_{s,w,d} \longrightarrow \operatorname{gr}_{t,v,d}.
$$

The two `GradeEmbedding` conditions with the identity group morphism specify exact lattice pullback and this action on the leading terms. The chosen move in the first field can differ from the given one.

The source of this variant is Waldspurger, *Endoscopie et changement de caractéristique* (preprint), §5.1, pp. 48–49, Lemme 5.1 (iii), together with the geometric normalizer correction in *Endoscopie et changement de caractéristique. Intégrales orbitales pondérées*, §§6.6–6.8, pp. 1802–1804. In the old coordinates a rational move $n$ is represented by $x=g^{-1}n$. Its descent equation is

$$
 (g^{-1}\sigma(g))\sigma(x)=x.
$$

This explains why the normalizer and residual fixer description of a move needs the paired coboundaries here. The character condition in `CarriesTo` also measures the displacement by $x$. No comparison of the individual values of the rational characters on $g$ in the two fields is assumed.
