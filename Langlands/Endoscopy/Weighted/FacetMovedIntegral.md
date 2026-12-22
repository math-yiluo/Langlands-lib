# The translated parabolic integral as a face average

`Transport.movedTest` is the finite Levi test obtained by combining the
translation in Waldspurger, *Endoscopie et changement de caractéristique*
(Ann. Inst. Fourier **59**, 2009), §5.4, p. 1792, with the radical integration
of §5.3(8)–(9). Write $\psi$ for the test at the translated position $v'$.
For a height $H$ and a permutation $\sigma$ of its ambient grade, the new test is

$$
\chi(H)\,\mathrm{radicalTest}_{w,v',d,c}(\psi\circ\sigma^{-1}).
$$

Here $w$ specifies the radical and $c$ is a common denominator for the depth,
root values and coefficient grading. `Transport.radicalTest` includes the ratio
of Lie lattice volumes from depth zero to depth $d$.

## Integral identity

`Inherited.Parabolic.RadicalMeasure.integral_eq_slice` identifies
`J.integral` divided by the volume of the translated compact with
`L.integral` applied to this test and the identity inclusion. The original
integral has the ambient discriminant and the reciprocal mass of the
translated radical intersection. The slice uses the Levi discriminant and
the normalized integral over the translated compact.

The assumptions include `At.Moves` for $n,\varphi,\psi$, a Levi slice,
`RadicalMeasure` at $v'$, vanishing of $w$ on Levi roots,
`RadicalIntegralStatement`, and invariance of `J.weight` under left
multiplication of its group argument by the radical. The element is regular
in the ambient group and its Levi centralizer lies in the image of the
initial Levi. The identity allows any Haar measure on the radical.

The proof changes variables by $x=n^{-1}yn$. Right translation by $n$
preserves the ambient Haar measure because it preserves the integral
subgroup of mass one, so its modular factor is one. Left translation
preserves Haar measure by definition. `At.Moves` identifies the two
domains and `radicalMass_moves` identifies the denominators.

For each $y$, the equation $nx=yn$ and right invariance under the integral
subgroup give $H_Q(nx)=H_Q(y)$. The assumed radical invariance and
`faceWeight_integral` turn the weight into the shifted Levi weight at $y$.
`test_moves` gives the inverse permutation in the test.
`RadicalMeasure.integral_test` then evaluates the innermost integral.
On quotient representatives the remaining factors agree by multiplication
of the inflated test by $\chi(H_Q(y))$. The argument keeps the original
order of integration.
