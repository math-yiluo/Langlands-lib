# Regular finite-place terms in the descent of X.7.2

`Langlands.Stabilization.Local.FiniteDescent.Statement` is the
finite-place calculation in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, X.7.2, pp. 1228–1229, especially
(2). It uses the sign convention of X.3.5, p. 1164, and the Weyl
weights of VI.6.11, pp. 745–746.

## Tests and orbital values

Use the family `S` of `FiniteEpsilon` for a rational proper twisted
Levi and a finite set \(V\) of finite places. The tests belong to the
nonarchimedean domain with the exceptional classes removed as in
VIII.4.4, pp. 975–977. `Applicable` requires a regular support witness
and two distinct places of relative cuspidality, here all finite.
`Realized` is the realization clause of `Twisted.TwistedMapStatement`
in semisimple coordinates for each Levi. In particular the actual map
`Twisted.epsilon` has orbital values \(I^{\tilde G,\mathcal E}_{\tilde M}
-I^{\tilde G}_{\tilde M}\) on the ambient strongly regular locus.

A `Row` uses a local twisted Levi \(\tilde L_v\) and a strongly regular
index \(\gamma_v\) at each place. In the Haar coordinates of the
comparison, its `term` at \(v\) is
\[
 \big(I^{\tilde G}_{\tilde L}(\omega_v,\gamma_v,f_v)
    - I^{\tilde G,\mathcal E}_{\tilde L}(\omega_v,\gamma_v,f_v)\big)
 \prod_{u\in V\setminus\{v\}}
 I^{\tilde L}_{\tilde L}(\omega_u,\gamma_u,f_{u,\tilde L}).
\]
The two cuspidality witnesses can be chosen so that every such term
vanishes if the local Levis miss all conjugates of \(\tilde M\) at
both witnesses. The same conclusion holds under the local inductive
equality `PadicKey.Agrees` at all the places.

For the selected Levi a `Class` uses a rational strongly regular point
and its scalar extensions in the chosen local charts, required to be
ambient strongly regular. The corresponding term equals the **negative**
of the product orbital evaluation of `S.h v` on the pure tensor of
the tests. At the other places this uses the compact constant term
embedded in the almost compact orbital quotient.

## Orbit coefficient

Let \(U\subseteq V\) and assume the local equality for the selected
Levi at every place outside \(U\). In X.7.2 this is where descent
restricts the distinguished places to \(V'\). For any finite sum of
the selected classes with complex coefficients \(b_j\), take its value
unchanged around a `Descent.LeviWeylOrbit` with Weyl groups
\(H\le N\le W\). Each translate in \(W/N\) has weight \(|H|/|W|\).
The statement identifies the resulting sum of the displayed terms
over \(v\in U\) with
\[
 -[N:H]^{-1} \sum_j b_j I^{\tilde M}_{\tilde M}
   (\omega,\gamma_{j,V},h_V^f).
\]
Here \(h_V^f\) denotes the finite tensor sum `S.total`. The scalar
is nonzero. The minus sign accounts for the order of subtraction in
(2) relative to X.3.5.

The statement starts at the regular terms of the splitting formula.
It leaves the derivation of that formula, the choice and transport of
global coefficients, and the contributions at infinity to the global
comparison.
