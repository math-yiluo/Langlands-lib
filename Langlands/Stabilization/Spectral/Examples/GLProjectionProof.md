# Central character projection on twisted general linear groups

`glProjection` proves `GLProjectionStatement`, the proposition and the
trace assertion of corollary (1) in Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, II, X.8.3, pp. 1244–1245, under the stated
spectral and transfer hypotheses. At the fixed pair \((\nu,c^V)\),
`GLPair.discrete` specifies a single constituent \(\pi\) of coefficient
one. Using `Realizes` and `trace_part`, the trace sum reduces to its
single term \(D(f)=\operatorname{tr}\pi(f)\).

Choose the automorphic sharp character \(\chi\) supplied by
`GLPair.extension`. The twisting character is trivial, so `extends_omega`
makes each component trivial on the ordinary rational image. Two choices
passing the root tests therefore agree on each local sharp group by
`glSharp`. Largeness of the displayed set gives global uniqueness by
`unique_of_large`.

Let \(a\) be a tuple of root classes for scalars \(z_v\) at the displayed
places. The proof of `assemble` multiplies the corresponding one-place
adelic scalar matrices to give \(g\), the identity elsewhere. The action
of \(g\) in \(\pi\) is multiplication by
\[
  \prod_v \mu_v(z_v) = \chi_V(a)^{-1},
\]
where \(\mu_v\) is the local central character and \(\chi_V\) is `evalAt`
for \(\chi\). The equality uses the root tests and quadraticity. By
`root_action` and `GLPair.pullback`, the translated test takes the value
\(f(g^{-1}y)\) at \(y\). Testing the integrated operator against each
continuous linear functional and changing variables by left translation
gives the same scalar multiple of the original integrated operator.
`character_of_integrated_smul` gives the trace formula for this translate.

For an arbitrary displayed sharp element \(x\), `generate` supplies a
root tuple \(a\) with the same class in the printed quotient
`LocalQuotient`, since the remaining ordinary factors lie in the local
kernels. Hence the two also agree in `HV`, the further quotient by the
image of the rational sharp diagonal integral off the display. For any
projecting character \(\xi\), `finer` gives descent of the weighted
translate to `HV`, and `ratio_class` gives descent of the character ratio.
Thus the calculation at \(a\) gives, for every \(x\),
\[
  \xi_V(x)D(\mathrm{move}(x,f))
       = (\xi_V/\chi_V)(x)D(f).
\]
`mean_comparison` replaces the printed mean by the mean over `HV`, each
normalized by its own order and with arbitrary lifts. By `mean_ratio`
the answer is \(D(f)\) for \(\xi=\chi\) and zero otherwise. Uniqueness
identifies the first case with `Matches`.

Finally `finer` at \(\chi\) equates the printed projection to the sum of
stable values with sharp character equal to \(\chi\). For each active
datum we may raise its character to the displayed level without changing
its adelic homomorphism. Uniqueness now identifies the equality test with
the root tests at **all** places. This gives exactly `selectedData` and
keeps each original endoscopic weight.
