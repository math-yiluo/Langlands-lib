# From first endoscopic maps to simultaneous transfer

`RealFirstAssemblyStatement` gives a conditional form of the proposition in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.6.6, pp. 1094–1095. It uses the descent argument of VIII.3.2–4,
pp. 962–964, with the compact lifting estimate of IV.3.5 cited on p. 1095.
The construction applies to each of rational theta, compact rational theta
and compact theta after stability of its summands.

## Coordinates

Fix Haar coordinates and a common real height space $A$. In `RealFirstRows`
the elliptic entry for $e$ is the first map of `RealFirst`, localized by the
smooth compact cutoff $b$ on $A$. Thus
\[
 \varphi_e(f,b)=\operatorname{cut}_{e,b}
 \left(\sum_s i_e(s)\,S\theta_{e,s}(f^{G'(s)})\right).
\]
Here $i_e(s)$ is `EndoscopicFamily.coeff`, with the Levi index in the
normalization of IX.6.6. In the inner principal case the identity summand
is read on the stable quotient after descent. `BoundedTransfer` includes
that descent for every summand.

In the simultaneous transfer diagram a proper pair $i$ can occur under
several elliptic entries. It has a single `RealLeviRows` family. Its
`value` at $(b,f)$ is
\[
 \sum_L d_{\tilde R}^{\tilde G}(\tilde M,\tilde L)\,
       \theta^{\tilde L,\mathcal E}_{\tilde R}(R', f_{\tilde L})[b].
\]
`constant` takes the ordinary constant terms and `Q.d` gives the descent
coefficients. The smaller first maps use `R L` and the stable subtraction
system `T` on ordinary rows already localized in `base b`.

## Inputs and conclusions

* `Symmetry` requires the permutation and transport data for the families
  and lifts of the compact automorphisms through the elliptic cutoffs.
* `Descent` requires stability on the smaller groups. At each relevant
  occurrence `Occurs` supplies ordinary descent after cutoff, stable
  reindexing and the centre and matching data of `EndoscopicDescent`.
  At each irrelevant occurrence `Obstructed` gives detecting induced tests
  and the packet or smaller-dimension alternative of `EndoscopicIrrelevant`.
* The input type spaces cover the invariant quotient. Assume bounded
  representatives under transfer and bounds for the stable summands in
  increasing levels. Cutoffs at a fixed level must land in the corresponding
  compact level for all $b$, and two successive cutoffs commute in the
  transfer coordinates.
* Use `RealEndoscopicBoundsStatement`, `FiniteCutoffsStatement` and
  `RealAssemblyStatement` with the component presentations of V.1.2 and
  the transfer chart of `RealAssembly`. The chart includes compact matching,
  injectivity and uniform bounds on compact inverses.

The first conclusion supplies a linear extended family satisfying the
three simultaneous transfer conditions of I.4.11, the cutoff interchange
and one level for all cutoffs of each input. Its elliptic projection is
$\varphi(f,b)$. The second gives a unique linear map to the product of
the almost compact height quotients with finite translate span, whose
transfer after every cutoff equals $\varphi(f,b)$.
