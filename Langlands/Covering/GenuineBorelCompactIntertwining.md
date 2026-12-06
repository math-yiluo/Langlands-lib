# Covered Borel intertwining in the compact picture

`borelFlatIntertwiningInCompactPicture` evaluates the coordinate intertwining
integral of a flat Borel section and divides by the Weyl-transformed Iwasawa
height at the evaluation point. For the permutation \(w\), the transformed
parameter at coordinate \(i\) is \(\nu(w^{-1}i)\). Independence of the diagonal
norms in an Iwasawa factorization makes the formula independent of the chosen
diagonal. The construction uses the same coordinate integral as
`borelIntertwiningIntegral`, with its existing convention for Bochner integration.

Right multiplication by a lift of a standard compact element preserves the
Iwasawa height. In a factorization \(g=\beta\kappa\), the right translate uses
the same \(\beta\) and multiplies \(\kappa\) on the right. Forming the flat
family therefore commutes with such right translations. The coordinate
integral itself commutes with every right translation by associativity. These
two facts give the compact covariance of the formula. When the evaluations
admit scalar meromorphic continuations agreeing with the formula on a
nonempty open set, the scalar identity theorem gives the same covariance on
their common domain of holomorphy.
