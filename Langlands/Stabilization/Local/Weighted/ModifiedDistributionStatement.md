# The modified point distribution and almost compact tests

`ModifiedDistributionLaws` combines the limit and estimate in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.5 (1)–(3), pp. 194–196, with the almost compact test
convention of II.1.6, p. 197, and the height multiplier of II.1.7
(1), p. 198. The input bounds are of the form in II.1.2 (3),
pp. 187–189.

Fix a source Levi, a point $p$ and `PointPerturbation` with its
Arthur data, Jordan decomposition, neutral centralizer quotient
measure and nontrivial approach to $1$ off the root walls. Use the
source character and ambient Haar measure. Write $W_f(t)$ for
`modifiedSum` and $K(f)$ for `modifiedJ`. The sum uses square root
discriminants of the perturbed semisimple parts and the root
corrections at half the imaginary parameter.

The hypotheses comprise the following data.

* `FaceHeights` relates the ambient and Levi heights. The projected
  modified and Arthur vectors lie on the restricted root lines.
  The latter vectors agree with the lower Arthur vectors on all
  nonzero restricted Levi roots.
* The restricted root characters are nontrivial and compatible with
  positive multiples along indivisible rays. The centralizer roots
  have the specified indivisible decomposition and the modified
  coefficients have the prescribed Arthur sums.
* For every compact test the ambient and lifted face densities are
  eventually integrable and all the faces satisfy the Jacobian and
  discriminant comparison. The Arthur errors on the normalized
  constant terms are bounded near $1$ in their own general positions
  by $c_{f,Q}r(t)^s$ with a common $s>0$. On the ambient filter,
  $r$ is eventually nonnegative and tends to zero.

Then $W_f$ tends to $K(f)$ with error at most $c_f r(t)^s$
eventually, for some $c_f>0$. There is a unique complex linear
distribution $J(f)=K(f)$ satisfying the height formula

$$
 J((b\circ H)f)=b(y)J(f),\qquad y=H(j(p)).
$$

It extends uniquely to a linear functional on almost compact tests
depending only on the $y$-slice, with value `modifiedAlmostJ`.
For the split calculation `splitAt` the result also gives
`PointPerturbation.Converges` and identifies `modifiedValue` with
$K$. This assertion concerns linearity in the test at a fixed
point. Extension in the geometric distribution variable requires
the orbital relations on that variable.
