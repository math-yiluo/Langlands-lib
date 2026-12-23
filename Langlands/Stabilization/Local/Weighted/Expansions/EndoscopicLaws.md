# Testing and regrouping endoscopic coefficients

`EndoscopicLawsStatement` gives consequences of the two conventions in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, I,
II.3.8, pp. 293–294, and the regrouping by lattice in II.3.9, pp. 295–296.
It concerns the coefficient for one Levi. Haar measures are fixed
compatibly and the two split tori use the residue-normalized absolute
value and the same denominator for root coordinates.

* With the identity term inserted as in II.3.8, `rhoIdentityJ` equals
  the ordinary coefficient restricted to stable distributions. The
  nonidentity terms cancel the corrections from II.3.5 (1).
* Each elliptic parameter has at most one class over $J$. The map on
  induction quotients takes the class of a distribution to the class
  of its transfer.
* For a functional $w$ on the ordinary quotient, `pairGerm` evaluates
  the distribution factor and retains the scalar germ. Applied to
  `rhoEndoscopicJ` it gives

$$
 \sum_i i_{\mathbf M'}(\tilde G,\widetilde G'_i)
 \sum_{J'\mapsto J} \xi^*\langle w\circ\operatorname{transfert}_i,
     \sigma^{G'_i}_{J'}(\delta)\rangle.
$$

Here `stableValue` is the pairing in the inner sum before pullback,
extended by zero outside the class set. `value` includes the pullback.
The weights are the ratios of center indices of II.1.12. Summing over
all $J$ gives the same expression with the inner sum taken over all
classes on the endoscopic side. This step uses the map on classes. It
is independent of the regrouping of the Levi spaces in II.3.9.

The comparison with the ordinary coefficient on a transferred input
in the general case of the proposition in II.3.8 is a further assertion.
