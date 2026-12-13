# Compact-test reduction for the invariant integral

`compactCartanTestReduction` proves `CompactCartanTestReductionStatement`.
It is an implication with four inputs. The approximation premise corresponds
to Wallach, *Real Reductive Groups I* (1988), 7.1.1, Theorem (1), printed
p. 227. The estimate and extension for compact tests correspond to Wallach,
7.4.5–6, printed pp. 246–247, and Bouaziz, *Intégrales orbitales sur les
groupes de Lie réductifs* (1994), §3.2, I2, printed pp. 579–580.

Fix the group, Cartan, positive system, coordinates and compatible measures.
Apply `invariantIntegral_regular_limit` using the regular orbital weight
premise. This supplies subtraction and pointwise convergence on the regular
set. Choose the sequence supplied by the approximation premise for each
Schwartz function and apply `extend_test_bounds` to the invariant integral
with the two compact-test premises. The resulting smooth extension gives
conclusion (iii) directly and (i) by restriction.

For (ii), every representative agreeing on the regular open set has there
the same word derivatives by `rhoCoverWord_congr`. The Cartan lies in the
maximal compact subgroup, so its points have Cartan decomposition with
zero vector part. Thus the Cartan length vanishes and the weight is one.
Apply the transferred pointwise estimate, take `ENNReal.ofReal` through the
nonnegative scalar and finite sum, and use `ENNReal.ofReal_toReal_le` on
each seminorm. Taking the two suprema gives the claimed bound with the
original constant and the left words, right words and exponents projected
from the given finite family.
