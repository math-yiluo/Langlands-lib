# Absolute convergence in the positive split half-plane

This module treats the Weyl integral of AGIKMS v3, §1.7, pp. 24–25, in the split step of §2.6, pp. 52–53. The positive half-plane convention is that of §2.7, Proposition 2.7.3, pp. 58–59.

Fix a `SplitRadical` and a Weyl lift from $P$ to $P$ whose representative is the image of the pinned matrix. Use the quotient measure transported from the additive Haar measure. Write $H$ for the diagonal generator and $d=\dim_{\mathbb R} F$. By `quotient_height` the height of the projected upper root at $x$ is $\log(1+\|x\|^2)H/2$. The exponent `order` is
$$
a=\frac{\Re\nu(H)+\rho(H)}{2}.
$$
`quotient_weight` identifies the pullback of the Weyl weight with the norm of `Split.deform` at $a$ applied to the constant function one. This has upper norm exponent $2a$. Since $\rho(H)=d$ by `SplitRadical.rho`, the condition $\Re\nu(H)>0$ implies $2a>d$. `integrable_weight` uses `UpperNorm.integrable` on this chart and the pushforward formula for integrability.

With a unitary inducing representation and the translation and conjugation laws `WeylLift.MeasureLaw` for this quotient measure, `operator` now uses `WeylLift.integralOperator` on the full positive half-plane. `realizes` proves that its values on smooth sections are given by the absolutely convergent Weyl integral.

`operator_coefficient` applies `SplitRadical.coefficient` to this construction. It gives $\gamma\,\Omega'_{w\nu}(Jf)=\Omega_\nu(f)$ for the resulting operator $J$ wherever the specified scalar formula holds, with the same cell, character and weight hypotheses as in `ArchimedeanSplitCells`. The scalar comparison on its strip requires more than positivity of the exponent. The quotient measure laws and both entire Jacquet families remain inputs.
