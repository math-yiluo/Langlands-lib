# Normalized transfer to the real elliptic double cover and scalar extension

For $d$ a real nonsquare, let $T$ be the real norm-one torus in
$E=\mathbb R[\sqrt d]$. Use the additive character of frequency $a\ne 0$,
the pinning scale $t\ne 0$ and Haar measures $\mu$ on $\mathrm{SL}_2(\mathbb R)$
and $dt$ on $T$. For a smooth compactly supported group test $f$, write
$g=\mathrm{realTransfer}(a,\mu,dt,t)(f)$. This uses `realLambda` in the
elliptic calculation of Kaletha, *Lectures on the Stable Trace Formula with
Emphasis on SL₂*, Example 3.37. The comparison uses the auxiliary extension
convention of Kaletha, *Covers of reductive groups and functoriality*,
Proposition 4.5.1 and Remark 4.5.2.

`realGenuineTransfer` and `realAuxiliaryTransfer` are the linear maps defined
by the two smooth lifts
$$
 G(p)=g(\operatorname{pr}(p))\operatorname{liftSign}(p),\qquad
 A(y)=g(y/\bar y)\rho(y),
$$
where $\rho:E^\times\to\mathbb C^\times$ has smooth complex values. The
lifts give `realTransfer_comparison` immediately. With a nonnorm indexing the
second rational orbit and compatible quotient measures at every regular
point, the following equivalences characterize the outputs on the full
smooth spaces.

* `transfersRoot_iff_eq_realGenuineTransfer` characterizes $G$ by `TransfersRoot`.
* `transfersAuxiliary_iff_eq_realAuxiliaryTransfer` characterizes $A$ by
  `TransfersAuxiliary` for any choice of $\chi$ satisfying `IsChi`, a torus
  character $\theta$ satisfying $\operatorname{rootParameter}(\chi,x)
  \theta(x/\bar x)=1$ for every $x$, and the additional scale $s\ne0$.

In each case pull the proposed test back through the smooth equivalence.
The corresponding orbital criterion in `RealNormalizedTransfer` gives
precisely equality to $g$. Applying the equivalence again proves uniqueness
and the orbital identity for the output.

The genuine image consists exactly of tests satisfying $G(p^{-1})=G(p)$.
The auxiliary image consists exactly of tests satisfying
$A(y^{-1})\rho(y)^2=A(y)$. Both are unchanged if the source test must have
the same regular stable integrals as an arbitrary prescribed $f_0$, including
the regular split orbital integrals. The inverse smooth equivalences convert
these conditions to inversion invariance on $T$. Apply `mem_range_realTransfer`
for the unrestricted image and `exists_realTransfer_fixed_regular_iff` for
the constrained image. These image assertions follow from the ordinary
real calculation and the explicit lifts.
