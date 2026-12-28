# Adjointness from absolute roots

This module derives the adjointness used to compare the original words at two reference actions in the normalization calculation motivated by Mœglin–Waldspurger I.6.3 (13), p. 164.

A `PeriodChart` presents the evaluation of a logarithmic cup using the absolute geometric torus, logarithmic torus, dual torus, and a scalar character on periods. It requires generation by coroots on the geometric and logarithmic sides and the two evaluation formulas on absolute roots. The logarithmic and dual tori use the flipped datum.

`Transport` uses a bijection of absolute indices and maps of complexes in opposite directions. It requires the maps on the geometric, logarithmic and dual tori to transport the corresponding roots and coroots. Both charts use the same scalar map and character. No commutative square of exponentials is needed as a further input. Coroot generation in degree zero and separation by roots in degree one prove those squares.

The left evaluation identity follows by checking geometric coroots. For the right identity the second chart supplies fundamental weight characters of its dual torus for a chosen base. The degree-zero period in that chart is a product of simple coroots evaluated on scalar periods. Its logarithmic image is the analogous product in the first chart. Evaluating each factor and using root transport proves the right identity. `Transport.adjoint` combines the two squares and both identities into `TorusLogCup.Adjoint`.
