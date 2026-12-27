# The integral over a fibre of ambient parameters

In Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.2.6, p. 269, the inner sum in (4) is identified with the upper
endoscopic integral on the transfer of a stable germ. This module isolates
that identification in the ordinary setting. It applies to the terms of
Arthur, *A stable trace formula III*, §3, (3.3), p. 30.

Fix an intermediate Levi indexed by $l$. In `ComparisonInputs` it plays the
role of $M$ in the upper pair $M\subseteq X$. Write $J$ for the endoscopic
integral of this pair. The map $\pi_l$ sends ambient parameters to parameters
at this Levi. Write $a_j$ and $b_v$ for their respective centre indices.

`LiftedGermFibre` means that $x$ is the transfer of a stable geometric
distribution $\delta$ for a Levi datum $i$ of index $b_v$. A specified
bijection identifies the ambient parameters for $i$ with the whole fibre
over $v$. Each lift $j$ is elliptic and has the corresponding ambient index.
Its term $Y(j,l)$ is the transfer of the stable integral at the corresponding
parameter on $\delta$. These conditions concern individual terms before
weighting.

`GermFibreEvaluationStatement` concludes that $b_v\ne 0$, that $x$ is
geometric, and that
$$
 \sum_{\pi_l(j)=v}\frac{b_v}{a_j}\,Y(j,l)=J(x).
$$
The factors use `endoscopicFactor` with division in $\mathbb C$. The
assertion requires no independent nonvanishing hypothesis on $a_j$.

`LiftedGermRow` prescribes a lower sum $z=\pi.\mathrm{lower}(n,l,u)$ and
requires these lifts for $x=u(v)$ on each elliptic $v$. The second assertion
gives nonzero Levi indices on that locus, geometricity of $z$, and a family
realizing the same sum with geometric arguments and the displayed integral
identities there. For Levi indices of type `Option H`, this last existence
assertion is `FibreGermValue`. The parameter bijections, the matching of the
individual terms and the lower sum are inputs. The factorization of the two
weights when changing the order of summation is a separate step.
