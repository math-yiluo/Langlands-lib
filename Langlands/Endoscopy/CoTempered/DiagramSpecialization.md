# Specialization through the image of the long operator

`MainDiagram.SpecializationStatement` isolates an implication in AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
Theorem 6.5.1 and Steps 1–5 of its proof (pp. 114–118). It concerns families of
actual induced section spaces. The classical data giving these families and
the hypotheses below must be supplied separately.

## Operators before identification

At a parameter $s$, use unprimed letters for the left column of `Fiber` and
primes for the right column, whose inducing data are Weyl translates. Each
column is as in `MainDiagram.Column`. Write $d:P_2\to P_1$ for `reorder`,
$q:P_1\twoheadrightarrow I$ for `quotient` and $i:I\hookrightarrow P_0$ for
`includeImage`. Thus $V=qd$ is the vertical map and $iq$ is the long map.
Write $S:P_2\to P'_2$ for `sorted`, $M:I\to I'$ for `maximal`, and
$B:P_0\to P'_0$ for `Bottom`. The intended normalizations of $S,B$ use
Langlands data and that of $M$ uses Arthur data.

The following hypotheses hold on a punctured neighborhood of zero.

* `Upper` is $BiV=i'V'S$, the unpaired rectangle of Steps 1 and 2.
* `RawComparison` expresses $M=aJ$, $B=bJ_0$ and $J_0i=i'J$ for maps
  $J:I\to I'$ and $J_0:P_0\to P'_0$. In Step 3 these are the unnormalized
  operators. The predicate records the equality needed from the two integrals.
* $a=hN$ and $b=hD$ with $h,N,D$ all nonzero there. In the application $h$
  includes the common measure and normalizing factors. The quotient is
  $N/D$ in this order.

## Regularity and identification at zero

`Charts` transports vectors from the zero fibers of $P_2,I$ and transports
outputs to the zero fibers of $I',P'_0$, by linear equivalences equal to the
identity at zero. `Regular` requires every algebraic dual coefficient of
$MV,V'S,i'M$ in these charts to be analytic at zero.

At zero `Identification` gives isomorphisms $e_2:P'_2\to P_2$,
$e_1:P'_1\to P_1$ and $e_I:I'\to I$. Its two `Natural` identities are
$e_1d'=de_2$ and $e_Iq'=qe_1$. The top and paired operators are $e_2S$ and
$e_IM$. Assume $M$ injective, $V$ nonzero and $Ve_2S$ nonzero at zero.
These last tests make it possible to detect the scalar by coefficients of
both regular paths.

## Conclusion

`ExtendsAtZero` asks for an analytic representative agreeing on a punctured
neighborhood. The quotient $N/D$ extends in this sense to $c\ne 0$. The
conclusion includes $V'S=c^{-1}MV$ at zero and `Commutes` for the paired
maps, so $(e_IM)V=cV(e_2S)$. The extension value is unique by
`LocalFactor.ExtendsAtZero.unique`.

`OnImage` also gives the extension of each coefficient of $Bi$ on sections
constant in the $I$ chart. Its value is the corresponding coefficient of
$c^{-1}i'M$. This leaves open the possibility of a pole on other sections
of $P_0$. The choice of $B$ at zero has no effect on any conclusion.
