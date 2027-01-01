# Character restriction on a single Levi height

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
III.2.6 (2), printed p. 338, compare the traces on the restriction of an
almost compact Levi test by fixing a height. `LeviSliceStatement` gives the
trace calculation on the resulting compact slice. Its support hypothesis
only uses the image of that height in the quotient.

Write $H=M.G(F)$ for the ambient Levi over a non-archimedean local field
of characteristic zero and take a topological untwisting extension
$G\xrightarrow{i}H\xrightarrow{q}D$ with twisting point $t$ and $d=q(t)$.
Assume $D/q(Z(H))$ finite and $q$ invariant under the rational automorphism
of $M$. The groups $G,D$ are locally compact, Hausdorff, totally disconnected
and second countable, with $D$ abelian. Use `LevelVolume` for the three Haar
measures, with the source measure on $H$. Fix `HeightAxes` for a quotient
height $h$ and a compact open subgroup $K$ of $D$. These include the unitary
extensions of continuous characters of $K$ and probability measures on the
horizontal, vertical and total tori, with the total measure Haar.

For $τ$ a `TemperedOmega` of $M$, write $ρ$ for its action and $A$ for its
origin operator. `LeviTwists` realizes $τ_χ$ by `TemperedOmega.unitaryTwist`
with the character $\widetilde χ\circ q$ at each continuous character $χ$ of
$K$. Its `values` evaluates a function of these tempered pairs and assigns
zero at discontinuous algebraic characters. The origin operator stays $A$.

The restricted action is admissible. Given a compact test $f$ supported
where $h(q(y))=h(d)$, the pullback $g(y)=f(i(y)t)$ is a compact test and

$$
\operatorname{tr}\big((ρ\circ i)(g)ρ(t)A\big)
=\operatorname{vol}(K)^{-1}\sum_χ\widetilde χ(d)^{-1}
\operatorname{tr}(τ_χ(f)).
$$

Here $\operatorname{tr}(τ_χ(f))$ is the twisted distribution including $A$.
Only finitely many trace values are nonzero. The same tempered twists work
for every such test. This form is derived from character projection and
height support, before substituting the output of the weighted character map.
