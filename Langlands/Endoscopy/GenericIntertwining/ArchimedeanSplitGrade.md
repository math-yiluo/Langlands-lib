# The smooth split coefficient as a tempered grade

For the split case in AGIKMS v3, §2.6, pp. 52–53, this module compares the actual integral from §1.7, pp. 24–25 with one character grade, in the local coefficient convention of §2.7, Proposition 2.7.3, pp. 58–59.

A unitary character datum $d$ has radial exponent $v$ with $\Re v=0$. The two `singleCharacter` definitions put it in a singleton list of real or complex Weil blocks. At a regular point $s$, `gamma_singleCharacter` expands `GradedFactor.gamma` using the singleton epsilon and L-factor formulas. The dual block gives the inverse character, so the scalar agrees with `d.gammaValue`.

Fix the full split chart `p`, its pinned lift `w`, a unitary inducing representation $\sigma$ and a continuous linear functional $\ell$ transforming under the norm-one diagonal by the character of $d$. The source and target Jacquet families are assumed to satisfy `EntireJacquet` for this same functional and the cell and character of `p`. For a nonzero additive character parameter $a$ and positive measure scale $c$, the real case takes $c^2=|a|$ relative to Lebesgue measure. The complex case takes $c=\|a\|$ relative to twice Euclidean area and uses the trace character.

For $0<\Re\nu(H)<1$, `real_coefficient` and `complex_coefficient` give
$$
 \gamma_d(s)\,\Omega'_{w\nu}(Jf)=\Omega_\nu(f),\qquad
 s=\frac{\nu(H)}{[F:\mathbb R]}-v.
$$
Here $J$ is `standardOperator`, the unnormalized integral with the same root measure pushed to its domain. The formula for $s$ puts $s+v$ in the real strip of width one or the complex strip of width one half. The proofs apply `operator_coefficient` with `law`, the radial character formula and `SplitFormula` for that field. No separate scalar comparison is assumed. The identification of a given ambient grade and the continuation of the two Jacquet families are outside this calculation.
