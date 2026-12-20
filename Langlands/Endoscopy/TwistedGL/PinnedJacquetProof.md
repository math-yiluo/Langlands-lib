# Pinned change of variables for the Jacquet functionals

`Langlands.Endoscopy.TwistedGL.pinnedJacquet` proves `PinnedJacquetStatement`.
It gives the left square on pp. 65–66 of Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered A-packets
of classical groups*, §3.2, with the Jacquet integral of §1.8, p. 27
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The source treats an irreducible tempered inducing representation. The
block formulation over a $p$-adic field assumes both `JacquetFamily`
hypotheses explicitly and allows an equivalence $e_i$ on each inducing
block. The proof compares the given families at every complex parameter.

Write $D^r$ for the reversed block shape, $\theta$ for `glTwist` and
$\theta s$ for the negative reversal of the parameter. Let $E$ be the
tensor product of the $e_i$ and $R$ the tensor reindexing `thetaTensor`.
The hypotheses include $\psi\circ c=\psi$ and $\omega_\theta R E=\omega'$.
For every section $f$ of the induction from $\pi'$ the conclusion is

$$
 \Omega_\theta(\theta s)\bigl(P_s I_s(e)f\bigr)=\Omega'(s)(f),
$$

where `source` identifies both induced models with their respective
spaces of sections. The auxiliary results below are in `JacquetTransport`.

## The Haar measure on the integration domain

The domain $C_D$ of `jacquetCell F D μ` is the upper radical of $D^r$.
Applying `glTwist_map_unipotentSubgroup` to $D^r$ gives the image of
$C_D$ under $\theta$. Taking the inverse of this restricted continuous
group isomorphism gives `cellEquiv` from $C_{D^r}$ to $C_D$. Its formula
on the ambient group is still $u\mapsto\theta u$ by involutivity.

Put $K=\mathrm{GL}_n(\mathcal O_F)$. Both $\theta$ and its inverse take
$K$ into $K$ by `glTwist_mem_maximalCompact`. In particular the preimage
of $C_D\cap K$ is $C_{D^r}\cap K$. For block sizes $n_i$, `cell_mass`
computes

$$
 \mu_D(C_D\cap K)=\mu(\mathcal O_F)^{\sum_{i<j} n_i n_j}.
$$

Indeed `conjugatedRadicalMeasure_integralSubgroup` applies to the scalar
entry product measure with identity conjugation and scale one.
`radicalEntryDimension_permute` gives the same exponent after reversal.
The pushforward of $\mu_{D^r}$ and $\mu_D$ are Haar measures on the same
second-countable locally compact group. They agree on the compact open
set $C_D\cap K$ containing the identity. `measurePreserving` applies
`Measure.haarMeasure_unique` with this set to obtain exact equality for
any common additive Haar measure $\mu$.

## Sections and integrands

`pull` first inverts `source`, induces the block maps, applies a chosen
pinned pullback and returns to the section model by `source`. For a
section $a$ in that model, `pull_eval` uses `source_eval` and
`PinnedPullback.eval` to give

$$
 (\mathrm{pull}\,a)(g)=R E\bigl(a(\theta g)\bigr).
$$

This formula also proves `pull_flat`, since $\theta k\in K$ for $k\in K$
and the tensor map is independent of the parameter.

The reversal permutation is fixed by `thetaWeyl`. Thus
`glTwist_weylRepresentative_reverse` gives $\theta(w_{D^r})=w_D$ for
the signed long representatives (`twist_long`), as in Lemma 3.2.1.
The hypothesis on $\psi$ gives $\chi(\theta u)=\chi(u)$ by
`entrywiseCharacter_upperTwist`. Consequently `integrand_eq` identifies

$$
 \omega_\theta\bigl((\mathrm{pull}\,a)(w_{D^r}^{-1}u)\bigr)\chi(u)^{-1}
 =\omega'\bigl(a(w_D^{-1}\theta u)\bigr)\chi(\theta u)^{-1}.
$$

`integral_eq` integrates this equality using `cellEquiv` and the measure
comparison above.

## Continuation through an arbitrary parameter

In `compare` take the line $s+zd$ with $d_i=-i$ in zero-based indexing.
The twisted line is $\theta s+z\theta d$ by `theta_line`. Both directions
have strictly decreasing real parts. Each `JacquetFamily.continues` gives
an open region containing all sufficiently large positive real arguments,
so the two regions intersect in a neighborhood of some real point.

Lift an arbitrary section at $z=0$ to a flat family and pull it back on
the twisted line. Both functional evaluations are analytic on $\mathbb C$.
On the common neighborhood the two `Continues.integral` identities and
`integral_eq` make them equal. The identity theorem gives equality at
zero. Specializing to a section in the image of `source`, `pull_source`
cancels the inverse comparison and `pinnedPullback_eq` replaces the chosen
pullback by the supplied $P_s$.
