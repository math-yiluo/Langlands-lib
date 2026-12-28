# Extension to Levi subgroups

Mœglin–Waldspurger, vol. 2, VII.9.3, pp. 925–926, compare stable weighted
values on a Levi with those on its inverse image in the simply connected
cover of the derived group. The comparison allows the local identity for
the two covers to descend with its coefficient unchanged.

`NonstandardLeviStatement` formulates the argument on stable orbital
quotients. Use \(A\) for the cover and \(B\) for the Levi, with towers
\(E,H\) of stable subtractions. The filters \(L,K\) specify support.
For the application they are the class filters at the identity in the
semisimple quotients, so `geometricAt` gives the unipotent distributions.
The argument works for any filters with the indicated properties.

`LeviCover` specifies the following data and hypotheses.

* The pullback \(p:B.Q\to A.Q\) preserves and detects vanishing of test
  germs. This supplies the surjectivity needed from vol. 1, III.3.5,
  pp. 351–353.
* A nonempty finite family of conjugations represents the double classes
  of VII.9.3. Their orbital translations have factor one and preserve
  stable evaluations near the specified support. At each node the
  primitive term on \(p^\vee\delta\) equals the covering primitive term
  on the normalized average of the conjugates of \(\delta\). This is the
  input from III.3.3 in the measure coordinates of VII.9.3. The primitive
  terms are the auxiliary averages in `WeightedForms`.
* Corresponding nodes have bijective families of proper elliptic terms,
  respecting children. `CentreSquare` gives isomorphisms of the sources
  and targets of the two fixed dual centre quotient maps that intertwine
  those maps. The weights are the reciprocal orders of their finite
  kernels, as in III.3.6 (1), pp. 353–355.

Then \(p^\vee\) maps the first supported submodule onto the second and
\[
 H.s_{P(n)}(p^\vee\delta)=E.s_n(\delta).
\]
For a second cover \(Q\), let \(J,T\) transfer tests on the covers and
on the Levi subgroups respectively. `LeviCover.Square` requires \(J\) to
preserve vanishing and \(JQ^*=P^*T\) on germs, with the stars denoting
test pullback. If \(E.s_n(\delta)=c\,E'.s_l(J^\vee\delta)\) on the first
cover's supported submodule, then \(T^\vee\) takes the first Levi's
supported submodule into the second and
\[
 H.s_{P(n)}(\gamma)=c\,H'.s_{Q(l)}(T^\vee\gamma).
\]
The scalar may in particular be the nonstandard coefficient for the
covers. This implication assumes the geometric inputs listed above and
the comparison upstairs.
