# Geometric support at a good toral leading term

`Langlands.Endoscopy.Weighted.Facet.leadingAbsolute` proves
`LeadingAbsoluteStatement`. Write \(z\) for the geometric leading lift and
\(x\) for the geometric sum of that lift and the deeper term. If
\(\operatorname{Ad}(g^{-1})x\) satisfies the split Lie bound at \(v\) and
depth \(d\), then \(g=h k\), where \(\operatorname{Ad}(h)z=z\) and \(k\)
preserves the split Lie bounds at \(v\) at every depth.

The proof applies `leadingAbsolute_of_originIwasawa` from `OriginCoreAssembly`
to `originIwasawa` from `OriginIwasawaProof`. The latter gives root elements
and an ordered Iwasawa decomposition for a chart whose root vectors come from
Weyl words. The freedom to order the roots lets the proof separate the
centralizing factors from those whose parameters must be integral.

The reduction in `LeadingAbsoluteShift` translates \(v\) to the origin by a
torus point and rescales by a scalar of valuation \(-d\). The rational
valuations needed for these operations occur in the separable closure by
`Langlands.LocalField.exists_ord_eq_rat`. Invertibility of the Weyl order in
the residue field allows `toralLeviDirection` to supply a grading whose
degree-zero roots are precisely those vanishing on the leading lift.

At the origin, `Chart.originCore_of_iwasawa` writes \(g=t u_M u_N c\).
The torus factor \(t\) and the degree-zero root factors \(u_M\) fix the
scaled leading lift, and \(c\) stabilizes all bounds at the origin. The
degree-zero part of the integral conjugate, after removing \(c\), is
\(Y=\operatorname{Ad}(u_M^{-1})x\), with \(x\) now scaled. On each positive
degree the bracket with \(Y\) has unit determinant because the leading root
values there are units and the deeper term has positive valuation.
`OriginCoreIwasawa` and `OriginCoreDegree` use the filtration and these
determinants to recover integral parameters of \(u_N\) degree by degree.
If the adjoint expansion has degree zero, the root factors already act
trivially. Thus \(u_N c\) stabilizes the bounds in either case. Undoing the
translation and scaling gives the asserted factorization.
