# Comparison and products in the adelic quotient

`descentSecondComponent` proves `DescentSecondComponentStatement`: its
first conclusion is `DescentAdelic.change_choice` and its second is
`DescentAdelic.multiply`. The two parts implement the calculations for
\(u_2\) of Mœglin and Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VII.7.6, pp. 883 and 885–886, and VII.7.7,
p. 894. The proof uses the theorems `descentCentralPair` (the local
homomorphism of `DescentCentralPairStatement`) and
`descentCentralProduct` (the global cycle of
`DescentCentralProductStatement`).

## Reduction to a global cycle

`equal_of_global` is the step common to both parts. Let \(a\) and \(b\)
be elements of the restricted product and \(t\) a global cycle of the
complex of centres such that, at every place \(v\), the ratio
\(a_v/b_v\) is the image of the class of \(t\) under the local map
`L.onH0` followed by the local map `push.onH0` to the torus complex.
The global map `push.onH0` sends the class of \(t\) to a global torus
class, and the compatibility square `DescentAdelic.square` identifies
its diagonal image with \(a/b\) componentwise. So \(a/b\) lies in the
range of `diagonal`, by extensionality in the restricted product, and
\(a\) and \(b\) have the same image in `Q₂`.

## Change of choices

Let two choices \(a\), \(b\) have fixed quotients related by
\(a.g_v = b.g_v\,\pi(h_v)\,g\), with \(h_v\) a fixed point of the local
simply connected group and \(g\) a global fixed point.

`change_choice` factors \(g = c(z)\pi(y)\) by the field `factors` of the
global cover. Applied to this factorization against the identity,
`descentCentralPair` gives a global cycle \(t\) with
`P.IsPair z 1 y 1 t`. At each place `restrict_pair` checks directly that
the restricted cycle `L.cycles t` is a pair for the restricted
factorization: its first component is trivial by construction of
`L.cycles`, its second is the image of that of \(t\), and the third
equation follows from that of \(t\) by `squareB` and `actSC`.

At one place, `compare_local` writes the local fixed quotient as the
product \(b.g_v \cdot e \cdot d\) in the local fixed group, where
\(e=\pi(h_v)\) and \(d\) is the image of \(g\) under `base`. The
homomorphism given by `descentCentralPair` at that place is evaluated on
each factor through a pair:

* on \(a.g_v\) and \(b.g_v\) through the pairs `a.pair v` and
  `b.pair v` of the two choices, using `a.factor v` and `b.factor v`;
* on \(e\) through the identity cycle, which is a pair for the
  factorization \(c(1)\pi(h_v)=c(1)\pi(1)e\) because \(h_v\) is fixed,
  so the value on \(e\) is trivial;
* on \(d\) through `L.cycles t`, using the fields `center` and `cover`
  of the place to rewrite the image of \(c(z)\pi(y)=g\).

Multiplicativity then gives that the ratio of the classes of the two
local pairs is `L.onH0` of the class of \(t\). After `push.onH0`, this is
the hypothesis of `equal_of_global` for `a.value` and `b.value`, so
`a.second = b.second`.

## Products of choices

Let `a.Product b c` hold. `multiply` applies `descentCentralProduct` to
the global data of the three choices, using the multiplication of the
global boundaries and the commutation of the global lifted boundaries.
It gives a global cycle \(t\) and, at every place, the identity
\(\mathrm{cl}(r_v)\,\mathrm{cl}(r'_v)/\mathrm{cl}(r''_v)
= \)`L.onH0`\((\mathrm{cl}(t))\) for local pairs of the prescribed
shape. The three local lift equalities \(w''=ww'\), \(i''=ii'\) and
\(k''=k'k\) rewrite the pair `c.pair v` of the third choice into the
shape required there, with the compact factors in reversed order; the
centrality of the boundaries of the compact lifts and the local
commutation hypothesis are taken from the choices and from
`a.Product b c`. After `push.onH0`, `equal_of_global` applied to
`a.value * b.value` and `c.value` gives
`a.second * b.second = c.second`.
