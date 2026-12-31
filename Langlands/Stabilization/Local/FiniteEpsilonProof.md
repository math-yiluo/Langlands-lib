# Evaluation of the finite epsilon tensor

`finiteEpsilon` proves [the four transfer identities](FiniteEpsilon.md)
for any family of auxiliary rows `d` at the finite places of the level.
Write \(T\) for `transfer d` and \(C\) for `S.constants`. The maps
\(h_i\) and their sum are the finite factors of the constructions in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.1, p. 1225, and X.7.2, p. 1228.

For a pure tensor in the target space, `productValue` evaluates
the tensor product lift defining \(T\) as the product of the local
`almostAuxiliaryValue` forms. By the first clause of
`AlmostAuxiliaryRestriction`, each form on an embedded compact class
agrees with its compact auxiliary evaluation. Applying this to the Levi
constant term gives \(c_j(f_j)\), with \(c_j=\) `c d j`. This step
preserves the transfer factor and inverse rational component index of
X.3.5 (1), p. 1164.

For a pure source tensor \(f=\bigotimes_j f_j\), `constantsValue` uses
this calculation in every slot. For `summand`,
`Finset.mul_prod_erase` separates the \(i\)-th slot, where evaluating
`Twisted.epsilon` gives \(D_i(f_i)\) by the definition of `defect d i`.
Every other slot still uses the compact calculation. Thus
\[
 T(Cf)=\prod_j c_j(f_j),\qquad
 T(h_i f)=D_i(f_i)\prod_{j\ne i} c_j(f_j).
\]
This is the finite-place factorization used in X.7.7, p. 1239.

Given `Key s`, put \(a_i=\) `value d s i`, the multiplier at the point
downstairs. The row equation in `Multiplies` gives
\(D_i(f_i)=a_i c_i(f_i)\). Reassembling the product proves
\(T(h_i f)=a_i T(Cf)\) even when some constant term evaluates to zero.
In `factor`, `PiTensorProduct.ext` and `MultilinearMap.ext` turn this
pure tensor calculation into an equality of linear forms. For every
algebraic tensor \(x\), linearity and finite distributivity now give
\[
 T\bigl(\textstyle\sum_i h_i(x)\bigr)
   = \sum_i a_i T(Cx) = \bigl(\textstyle\sum_i a_i\bigr) T(Cx).
\]
This supplies the finite-place calculation leading to X.7.7 (1),
p. 1240. The global vanishing of the multiplier sum is a separate claim.

The cited edition is `moeglin-waldspurger-2016-twisted-stabilization-2`
(SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
