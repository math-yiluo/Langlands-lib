# Character changes for induced twisted operators

`LiftInductionMultiplierStatement` compares the operators arising from
the construction in Waldspurger, *La formule des traces locale tordue*,
§§2.8–2.9, pp. 40–42, under the imaginary twists of Mœglin–Waldspurger
IV.1.2, p. 429, and the first character change in IV.1.6, p. 438. It
uses the inverse character in the section formula of `InductionTransport`.

Let $C$ be a multiplier from $\omega$ to $\omega'$ with ordinary
character $\chi$ and unit modulus factor $b$ on the twisted space.
Take a lift $p$ and pairs $P,Q$ with its Levi. Use split shifts for
$\chi$ on both pairs and the corresponding comparison maps $V,W$
of `InductionMultiplier`, from the old inductions to the modified ones.
Given a unitary ordinary intertwiner $J$ from the induction for $Q$
to that for $P$, `modifyIntertwiner` is $J'=VJW^{-1}$. It intertwines
the modified ordinary actions.

If $T$ is induced from $p$ with $J$, there is a unique point operator
$T'$ induced from the modified lift with $J'$. For the extensions to
the twisted space one has
$$
  \widetilde\pi'(\gamma)Vx=b(\gamma)V\widetilde\pi(\gamma)x.
$$
This follows at the inducing level from
$\chi(\operatorname{ad}_\delta g)\omega(g)=\omega'(g)\chi(g)$, where
$\delta$ is the point of the lift. The phase $b(\delta)$ changes the
fibre operator, and left translation supplies the rest of the factor.

Consequently, in every chart and for the same measure, the trace graph
for the new representation at $f$ is the trace graph for the original
representation at $bf$. This equivalence includes the trace class and
vector integrability requirements in `OmegaRepresentation.HasTrace`.
The statement prescribes the comparison of the two ordinary intertwiners.
It does not assert compatibility of independently chosen normalizations.
