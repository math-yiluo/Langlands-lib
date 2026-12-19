# Continuing the Jacquet value on an outer test

For a refinement $S$ of a parabolic $Q=LU$, write $o$ for the outer Jacquet
cell, $x=o.\mathrm{long}^{-1}$, and $\mu$ for the specified outer Haar measure.
`Refinement.IsTestJacquet` expresses a local relation between an inner
linear form $\Omega$ and a direct linear form $\Lambda$. There is an identity
neighborhood in the outer domain such that, for every compact open subgroup
$W$ inside that neighborhood and every direct section $f$ with
$\operatorname{slice}_{xy}(f)=\mathbf 1_W(y)\varphi$, one has
$$
  \Lambda(f)=\mu(W)\,\Omega(\varphi).
$$
The volume is the real measure embedded in $\mathbb C$. When the outer
integral represents $\Lambda$ on all sections and the outer character is
trivial on $W$, `IsOuterJacquet.test` evaluates the indicator integral to
give this equality.

## Passage from the initial convergence region

This is a derived method for the local coefficient comparison of AGIKMS
§§1.8, 2.1 and 2.3. `isTestJacquet_of_continues` uses an ambient continuation
on a connected open region $R$ containing zero, with initial open region
$A\subset R$. It assumes the inner Jacquet formula on $A$ with the
representative correction `shiftFunctional` and analyticity of inner values
on flat families throughout $R$. The coordinate, character, representative,
half modulus, measure calibration and compact subgroup hypotheses of
`JacquetStages` apply on the initial region. The outer character must be
trivial near the identity. The inner subgroup model must be compatible with
the ambient one, which contains $x$.

Choose a test subgroup inside the ambient compact subgroup and the kernel
of the outer character. Lift the given direct section at zero to a flat
family $f_t$. By `flat_outerTest` the test persists, with flat inner slice
$g_t=\operatorname{slice}_x(f_t)$. On $A$, `isOuterJacquet_of_jacquet`
and the indicator integral identify the full Jacquet value with
$\mu(W)\Omega_t(g_t)$. This last expression is analytic on $R$. The identity
theorem in `JacquetCell.Continues.eval_zero` therefore gives the formula at
zero without integrating an outer family at zero.

`isTestJacquet_of_stages` takes both ordinary Jacquet continuations as
inputs. It requires the initial and continuation regions of the inner family
to contain the respective ambient regions, and the shifted inducing form
to equal the fixed inner inducing form on $A$. These comparisons concern one
side of an intertwining operator at a time. The results assume the indicated
continuations and make no assertion of their existence.
