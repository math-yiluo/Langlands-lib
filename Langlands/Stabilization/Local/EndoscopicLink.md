# The endoscopic link on the span of transfers

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.4.1(i), pp. 970–972, express the compact endoscopic integral as
\[
 {}^c I_M^{G,\mathcal E}(\gamma,f)=
 \sum_{L\in\mathcal L(M)} I_M^{L,\mathcal E}
        (\gamma,{}^c\theta_L^{G,\mathcal E}(f)).
\]
`LinkExpansion.EndoscopicLinkStatement` gives the finite regrouping and this
identity under the ordinary link `CompactSystem.LinkStatement` of VIII.1.9(3)
and the following hypotheses on the orbital and transfer data. All Levis,
including both endpoints, occur in the finite type `L`. The spaces `V l` are
the almost compact orbital quotients in the application.

## Regrouping

`LinkExpansion` fixes a Levi datum, a stable distribution and an input test
class. Its `Weighted.LeviProjection` projects each ambient parameter $t$ to
$b$ at $l$. The elliptic projected data index the Levis in the corresponding
endoscopic group by equality of split components (p. 971). `term t l` is
zero for a nonelliptic projection. Otherwise it evaluates the stable weighted
form `S l b` on the stable compact theta value `η l b t`. This form is linear
on stable classes, using the stability cited in the remark on p. 970.

The centre indices are $m$ at the fixed datum, $n_{lb}$ at the intermediate
datum and $n_t$ at the ambient datum. `weight` identifies the ambient coefficient
with $m/n_t$ on elliptic data and zero elsewhere. Intermediate elliptic indices
are nonzero. `Assembles θ` is the first-map transfer formula of VIII.3.1 and
3.4 at each elliptic $b$. It identifies the transfer of `θ l` with the sum of
`η l b t` over the fibre, weighted by $n_{lb}/n_t$ on ambient elliptic data.
`lower` evaluates the endoscopic distribution at $l$ using coefficients
$m/n_{lb}$. `RegroupStatement` equates the two orders of summation.

## Single transfers and the quotient

`TransferLinkStatement` uses `Computes` of `EndoscopicQuotient` for `G`, the
compact integral on sums of transfers. Its conclusion applies to every element
of the range of `leviTransferSum E U`. In the intended use the spaces `U i`
are the allowed stable geometric distributions with the regularity of VIII.4.1(i).
Identification of the range with the desired geometric distributions uses the
transfer presentation of II.1.15. The forms `P l` are the ordinary endoscopic
weighted integrals. For each single transfer the hypotheses are alternatives.

* `Principal` records the identifications for the identity datum in the
  quasisplit inner case. The compact integral agrees with the ordinary compact
  value and the forms satisfy the ordinary invariant expansion for $J$. The
  two ordinary recursions give the input to VIII.1.9(3). Above $M$ one uses
  VIII.3.8 by induction. At $M$, the form factors through stable projection
  and the two theta values have equal projections by VIII.3.1(2).
* `Transferred` identifies the individual integral with
  `EndoscopicFamily.compactIntegral`, specifies the transfer and lower
  evaluations just described, and takes VIII.4.1(ii) on the smaller ambient
  groups as the expansion of each stable value into `term t l`.

These hypotheses leave the geometric indexing, assembly and the indicated
inductive identifications to the application. There is no assumption that the
ordinary and endoscopic theta values are equal at $M$.
