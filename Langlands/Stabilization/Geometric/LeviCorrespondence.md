# The change of Levi family in the geometric expansion

`LeviCorrespondenceStatement` isolates the argument on pp. 134–135 of
James Arthur, *A stable trace formula I. General expansions*, §10, between
(10.8) and (10.9). It also applies to the same rearrangement on p. 139.
Fix one test function and use `D : LeviExtensionSum E` for the extension
data of (10.8).

## Inputs

* Each proper Levi label \(R\) of the quasi-split group has a rational
  Levi map into the distinguished component of a `GlobalQuasiSplitTwist`.
  `matching` uses `Vanishing.ComesFrom`, so that membership requires a
  rational Levi transport to an original component of the multiple group.
* `LocalFormula` is the identity
  \(B_{R'}=I_R^{\mathcal E}-\epsilon(G)S_R^G\) on the individual stable
  indices. This uses (6.2) in the quasi-split case and (9.1) otherwise.
  The field `S` is ignored outside the quasi-split case.
  `VanishingInput` is the instance of Theorem 9.1 for \(I_R^{\mathcal E}\)
  on the given test.
* For a proper Levi label \(j\) of \(G\), `Y j : LeviRows` gives the
  datum weights, stable coefficients and values of \(I_M^{\mathcal E}\)
  appearing inside the Weyl factor \(a_j\) in (10.9).
  `Classes` specifies the common conjugacy classes, the Weyl actions and
  their orbit labels, the two individual Weyl ratios and the isomorphisms
  of relative Weyl groups. `Transport` on a matching pair of labels gives
  bijections on elliptic data and on the stable basis for each datum.
  Each datum weight, coefficient and value is preserved separately.
  The Levi representatives, Weyl actions and these identifications are
  geometric inputs.
* Assume finite support on each stable basis for the products of
  coefficients and values in `Y`, and for the analogous products with
  `B`. The latter is a conclusion of `LeviExtensionSumStatement`.
  The data and quasi-split Levi labels are finite. The stable bases may
  be infinite.

## Result

Write \(A_R(V)\) for `D.aggregate R V`, the weighted sum over elliptic
data and stable indices, and \(c_R=|W_0^R|/|W_0^{G^*}|\). The statement
gives

\[
 \sum_R c_R A_R(B_R)
   =\sum_j a_j\,(\texttt{Y}\,j).\texttt{sum}
     -\epsilon(G)\sum_R c_R A_R(S_R^G).
\]

The first term on the right has the Weyl ratios for \(G\). The correction
term still runs over all proper Levis of \(G^*\) when \(G\) is quasi-split.
The statement also gives finite support of the weighted stable summands
on the quasi-split side for \(I_R^{\mathcal E}\) and, when applicable,
\(S_R^G\). It uses the vanishing theorem as a premise and leaves the
conversion of the surviving stable sums to extended orbital sums to the
transfer calculation at a fixed Levi.
