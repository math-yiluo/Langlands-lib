# Comparison for a single elliptic datum over a quasisplit inner space

`RealFirstComparisonStatement` derives two links and their differences from
`RealIntegralLinkStatement` and explicit transfer hypotheses. The sources are
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.7.1(iii), pp. 1102–1103, IX.7.2(iii), pp. 1103–1105, and IX.7.5, pp. 1110–1111.
These are the steps before the compactness and spectral arguments for IX.6.11.

## Intermediate Levis

Fix a relevant elliptic datum $M'$ for $\tilde M$ and an input $f$.
Use one `RealComponent` for the underlying space. Write $m$ for the slot of
$\tilde M$ and $g$ for `O.N.top`. The ordinary compact maps are `R.theta` on
`O.test f`, and the compact integral uses `O.N.onTest` on a representative,
with the Haar measure and normalized weighted integral of `RealIntegralNode`.
The invariant recursion is `RealInvariantRows.invariant`. The first maps use
`EndoscopicFamily.theta` with its coefficients `Coefficient.iLevi` cast to
$\mathbb C$, including the principal contribution when present.

For a fixed input, `RealProperFibres` describes the terms at $i\ne m$, including
$g$ when $m\ne g$. Its projection sends ambient parameters $t$ to Levi data
$s$. The coefficients are zero off the elliptic locus and otherwise the ratio
of the two center indices. `lower i v` sums $S_{i,s}(\operatorname{tr}_{i,s}v)$
with the lower coefficients. In the orbital formula $S$ represents the stable
invariant orbital form. In the composition formula it represents stable rational
theta. Here are the two alternatives in each implication.

* For the identity datum the first compact values agree with the ordinary
  values after the indicated projection, and the lower maps off $m$ agree
  with the projected ordinary ones. These are the principal identifications.
* For the other data `Expands` assumes the stable link in each ambient
  endoscopic group, with the bottom term separated using the diagonal map.
  A coefficient-preserving parameter equivalence identifies those terms with
  the individual stable entries of the first map at $m$. For $i\ne m$ only,
  the transfers of the intermediate ordinary compact maps are the sums of
  the stable compact entries `η` on each fibre with the intermediate
  coefficients. This is the use of IX.6.11(A) by induction.

## Orbital formula

Take $\delta$ a stable regular distribution on $M'$ in the indicated coordinates,
$\gamma$ its transfer via `E.transfer.dualMap` and `O.dist`, and $d$ its stable
orbital evaluation. Assume $I_m(\gamma,v)=d(\operatorname{tr} v)$. Write $c_i$
for ordinary compact theta, $F$ for first compact theta, $I^E_i$ for `X.lower i`,
$cI^E$ for `P.row δ f` and $cI$ for the ordinary compact integral.
`RealFirstOrbitalStep` gives
\[
 cI^E=d(F(f))+\sum_{i\ne m} I^E_i(c_i(f)).
\]
Under the quasisplit comparison of MW V.1.13 extended to almost compact inputs,
$I^E_i(v)=I_i(\gamma,v)$ off $m$, it gives IX.7.5(1)
\[
 cI^E-cI=d(F(f)-\operatorname{tr} c_m(f)).
\]
In particular agreement of the compact theta values implies IX.6.11(B) at this
input. The comparison of the invariant forms is an explicit hypothesis.

## Composition formula

Take $m$ least and write $b_i$ for ordinary compact rational theta built from
`ψ`, $q_i$ for ordinary rational theta with $q_m=1$. Assume relation (2) of
IX.5.12 between `R.φ`, `ψ` and $q$. With $B,Q$ the first compact rational and
rational maps and $Q_i^E$ the corresponding `X.lower i`, `RealFirstThetaStep`
gives
\[
 F(f)=B(f)+\sum_{i\ne m} Q_i^E(b_i(f)).
\]
For $m\ne g$, assume the lower rational maps agree with the transfers of $q_i$
at interior Levis and $Q_g^E(b_g(f))=Q(f)$ at the top. Then IX.7.5(2) reads
\[
 F(f)-\operatorname{tr} c_m(f)=B(f)-\operatorname{tr} b_m(f)
       + Q(f)-\operatorname{tr}(q_g(b_g(f))).
\]
Writing the last input as $b_g(f)$ retains the compact inclusion. The expansion
immediately before (2) is read with the first compact map on the left, as in
IX.7.2(iii) and the definition of the difference at the start of IX.7.5.
