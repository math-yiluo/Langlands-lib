# The first two terms of the proper Levi comparison

Mœglin–Waldspurger, *Stabilisation de la formule des traces (tordue)*,
vol. II, X.5.8, pp. 1217–1218, evaluate an invariant weighted character on
the discrete part for a Levi and subtract endoscopic weighted characters on
its smaller groups. In X.5.11, p. 1219, the family includes every relevant
elliptic datum. This module treats the step at one pair $(\nu_M,c_M^V)$.
Here the group of the spectrum `S` is the Levi itself.

`LeviCharacter` supplies the quotient measures, factors and evaluated local
characters of X.4.9 (1), p. 1201, for a fixed ambient test and outside label.
The integrals defining its value $W_i$ must converge. A common bound by
compact types is required on the constituents with $W_i\ne 0$. These are
input conditions on the analytic realization. One can extend the data by
zero on unused constituents. The evaluation on $a$ is $\sum'_i W_i a_i$,
and `active a` consists of the indices with both factors nonzero.

`AdelicLeviComparisonStatement` assumes semi-finiteness of the invariant
discrete coefficients `d`, the hypotheses `B.Inputs` for the family of
transfers, and the individual equalities `Compares` of X.4.9, p. 1202.
The last hypothesis identifies the endoscopic values on matching source
pairs with evaluations on their coefficient rows. There is no finite list
of constituents specified in these equalities.

At each admissible level the assertion gives finite active sets for the
invariant projection and `B.atPair`, and even a finite union of active sets
over **all** matching source rows (`transferred`). It gives finite support
of the restricted endoscopic values per datum and identifies their weighted
sum with the evaluation on `B.atPair`. Two consequences follow.

* For the proper family and a quasi-split inner twist with trivial character,
  (1) minus the positive sum in (2) equals the evaluation on the projected
  stable subtraction. Its active set is finite as well. Term (3) of X.5.8
  still has to be subtracted to get the stable weighted character.
* If the projected discrete coefficients equal `B.atPair`, the invariant
  evaluation equals the weighted endoscopic sum. For the full family this
  coefficient hypothesis is the instance of X.5.10 for the given Levi pair.
