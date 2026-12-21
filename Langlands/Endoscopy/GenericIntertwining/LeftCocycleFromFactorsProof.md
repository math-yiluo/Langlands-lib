# Evaluation of normalized left translations on sections

`leftCocycleFromFactors` proves `LeftCocycleFromFactorsStatement` under
the compatibility, discrepancy and central action hypotheses of the
[statement](LeftCocycleFromFactors.md). This is the section calculation
in AGIKMS, arXiv:2410.13504v3, Appendix A.6, proof of Lemma A.6.1,
pp. 151–156 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
Write $z$ for `p.z`. The convention in `LiftProduct` is
$\tilde w=\tilde b\tilde a z$, so the paper's $z(w_2,w_1)$ is $z^{-1}$.

For an element of the parabolic whose $n$th power is trivial with $n>0$,
the positive half modulus also has $n$th power one. Its nonnegative real
value is therefore one (`Parabolic.half_of_pow_eq_one`).
`Parabolic.eval_torsion` applies section equivariance to the inclusion of
a torsion Levi element $m$ and obtains $f(mg)=\pi(m)f(g)$ because the Levi
projection of this inclusion is $m$. For the starting parabolic $D$,
`LiftProduct.correction_of_pow_eq_one` applies the same modulus calculation
to the inverse discrepancy. If $(z^{-1})^n=1$ with $n>0$, this gives
$\mathrm{correction}_p(\pi)v=\pi(z^{-1})v$.

`leftCocycle_of_scalar` works with the actual source parabolic $Q$ of the
translations. By extensionality and the identity action of the target
cast, at $g$ the direct side is
$\kappa_{21} f(z^{-1}\tilde a^{-1}\tilde b^{-1}g)$. The previous
calculation reduces it to
$\kappa_{21}\pi(z^{-1}) f(\tilde a^{-1}\tilde b^{-1}g)$. Thus the
identity $\kappa_{21}\pi(z^{-1})v=\kappa_1\kappa_2 v$ suffices, since
scalars commute. Finally $z^{-1}=e(x)$ has square one by hypothesis and
its action is $\chi(x)$. The identity follows by coercing the equality
$\kappa_1\kappa_2=\kappa_{21}\chi(x)$ of complex units to complex numbers.

`leftCocycleFromFactors` applies `leftCocycle_of_liftScalar` to the
proved scalar identity `liftScalar`.
