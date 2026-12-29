# From measured orbit extensions to ordered constant terms

`PacketTable.Transfers.orderedDescent` proves
[`OrderedDescentStatement`](OrderedDescent.md). The proof first shows that
normalized orbital integrals satisfy `CompatibleValues`. It then applies the
coefficient comparisons of `MeasuredDescent` to these values.

## Changing representatives

For an ordinary orbit $A$ and a test $f$, write $v_f(A)=d(A)I_A(f)$,
where $d(A)>0$ is its discriminant multiplier and $I_A(f)$ is the integral
on the centralizer quotient. Since the character is trivial, the integrand
at the class of $x$ is $f(x^{-1}A.\mathrm{point}\,x)$. Pull back the
integral for $B$ along the given measure-preserving measurable equivalence
from the quotient for $A$. Choose representatives of a class and its
image. The hypothesis on their conjugates makes the two integrands equal,
so $I_A(f)=I_B(f)$. Thus $d(B)v_f(A)=d(A)v_f(B)$.

## Evaluating a row

`LocalGroup.Measured.eval_eq` applies the same change of variables to each
term $j$ of a packet row, using the equivalence in `Measured.quotient`.
If $h=f\circ\iota$ in the chosen coordinates, that equivalence identifies
the orbit integrand for $h$ with the packet integrand for $f$. Positivity
of $d(A_j)$ gives
$$
  \frac{w_j}{d(A_j)}v_h(A_j)=w_j I_{A_j}(h).
$$
Summing gives the original row distribution evaluated at $f$.
`Ambient.eval_eq` takes $\iota$ to be the inclusion of the open acting
group and $h$ to be the restriction of $f$.

For a cut $C$ and an extension of a Levi orbit $A$ to an ambient orbit
$A'$, apply [`parabolicOrbit`](../SimultaneousTransfer/ParabolicOrbit.md)
with trivial twists and character to the restricted test. The cut supplies
the Iwasawa formula and the ambient orbit supplies integrability. The
extension identifies the points and centralizer measures and gives the
commutator Jacobian $a$ with $d(A')=d(A)\,\mathrm{root}(A)\,a$. The chart
constant term on the restricted test is `C.constant f`, so
$$
  v_{f|_H}(A')=v_{C.\mathrm{constant}(f)}(A).
$$
`Extension.eval_eq` uses this equality in each term, retaining the Levi
coefficient $w_j/d(A_j)$, and applies `Measured.eval_eq` in identity
coordinates on the Levi.

## The common coefficients

Fix the cut, Weyl label and regular Levi parameter. Use the single finite
family $c$ given by `MeasuredDescent`. On the source, its first coefficient
identity applied to the restricted test gives the desired equality for
every test, hence for every supported test. On the ordered target, apply
the second identity to the two restricted tests separately.
`Distribution.tensor_apply_tensor` expresses evaluation on the ordered
pair and on its constant terms as products of the corresponding row
values. The two identities therefore give both clauses of
[`OrderedCuts.Descent`](OrderedLevi.md) with the same $c$. The existence
of the measured rows, extensions and coefficient comparisons remains a
hypothesis.
