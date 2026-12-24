# Comparing two Rankin–Selberg normalizers

`RowFactorRatioStatement` states a consequence of the factor and duality
compatibilities of the local Langlands correspondence. It concerns the scalar
in the proof of Proposition 4.5.2 of Atobe, Gan, Ichino, Kaletha, Mínguez and
Shin, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, §4.5 (TeX lines 6965–6987). It uses their
modified gamma factor (§1.7, lines 1757–1758) and the Artin convention of
Appendix F.4 (lines 14977–15015). The formulation with common infinitesimal
parameter is a derived statement. This module gives no proof.

Let $E/F$ be a finite extension in a common algebraic closure of a $p$-adic
field $F$. Fix a full correspondence over $E$, a nontrivial unitary additive
character $\psi$ of $E$ and a self-dual Haar measure. Write $\phi_A$ for
`associatedArtinRep A`. Let $P,Q,Q'$ be smooth representations of positive
ranks with respective parameters
$$
\bigoplus_{i\in\mathrm{Fin}(m)}\phi_{Y_i},\quad \phi_B,\quad \phi_{B'}.
$$
Here $Y_i,B,B'$ are Arthur representations, and $B,B'$ have the same
dimension and give equal infinitesimal parameters (`artinLambda`).
`MixedOperators.HasParameter` specifies each sum by its trace after
`standaloneWeilEquiv` and uses the Artin normalization `GLNormalization.artinMap`
of the given correspondence. The single summands are indexed by `Fin 1`.

For any certificates of the L-polynomial $L$ and epsilon monomial
$e=(c,k)$ of $Q\times P^\vee$, `rowNormalizer` is the single factor in
`NormalizedIntertwining.NormalizingFactor`. For residue cardinality $q$ it is
$$
r_Q(z)=\frac{L(q^{-(1+z)})}{L(q^{-z})\,c q^{-kz}}.
$$
Thus the local L-function is $1/L(q^{-z})$ and $r_Q$ is the inverse modified
gamma factor. Define $r_{Q'}$ with certificates for $Q'\times P^\vee$ at the
same character and measure. Write $M(\phi,z)$ for `Parameter.monodromyFactor`,
which retains both Euler terms and the determinant correction to epsilon.
The assertion on a punctured neighborhood of zero is
$$
\frac{r_Q(z)}{r_{Q'}(z)}=
\prod_i\frac{M(\phi_{Y_i}^\vee\otimes\phi_{B'},z)}
             {M(\phi_{Y_i}^\vee\otimes\phi_B,z)}.
$$

The reason for this formula is that the pair comparison sends the smooth
contragredient to the ordinary dual parameter. The tensor product distributes
over the sum and the factors multiply on direct sums. In each quotient the
underlying Weil representations coincide because the infinitesimal parameters
agree. Their common Weil epsilon term therefore cancels as in
`Parameter.normalizedGamma_div`. The remaining terms only require the
inertia and Frobenius data and monodromy, transported from the standalone
Weil group of $E$ to its subgroup model over $F$. This also explains why
$\psi$ does not occur on the right. The statement makes no regularity claim
at zero and imposes no parity condition. In the mixed comparison, $B$ is the
diagonal restriction, $B'$ the swapped block, and the equal infinitesimal
parameters result from inserting the same norm diagonal into both factors.
