# Proof of the extension constant identities

`lambdaPowers` proves `LambdaPowersStatement`. The argument first obtains
two identities for a supplied system with its fixed reciprocity family.

* `determinant_sq_of_neg_one` takes any continuous exact virtual class $x$.
  Applying `epsilon_neg` twice at the same lift $w$ of $-1$ returns to the
  original character and multiplies the epsilon value by $\det(x)(w)^2$.
  Cancel the unit epsilon value to get $\det(x)(w)^2=1$. This argument
  applies in particular to the induced line and to the induced quadratic
  character in the unitary case.
* `constant_mul_opposite_dual` applies the spectral part of
  `NonabelianSystem.dualFunctionalEquation` at $s=1/2$. The original
  measure serves as its own Fourier dual. The product of the constant for
  $x$ and that for $x^\vee$ at the opposite character is one.

The trivial line is self-dual by `continuousDual_characterClass`.
`CommonClosure.continuousDual_induce` gives the same property for its
induction. In `extensionLambda.mul_opposite` apply the second identity to
both classes and divide, using compatibility of trace pullback with the
opposite character. Thus $\lambda(\psi)\lambda(\bar\psi)=1$.

Finally `extensionLambda.opposite`, with the proved
`Inductive.systemInductionCorrection`, gives
$\lambda(\bar\psi)=d\lambda(\psi)$ for
$d=\det(\operatorname{Ind}_{W_L}^{W_E}1_L)(w)$. The first identity gives
$d^2=1$, so cancellation in $d\lambda(\psi)^2=d^2$ proves the square
formula. Squaring again gives the fourth power.

This proves the two numerical inputs for p-adic extension constants in
AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
Appendix A.6, proof of Lemma A.6.1, pp. 155–156. Identifying the Weil
action on the corresponding root spaces is a separate geometric input.
