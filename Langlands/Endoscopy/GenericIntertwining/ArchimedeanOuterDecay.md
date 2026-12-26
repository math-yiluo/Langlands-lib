# Scalar decay for the outer Jacquet integral

`OuterDecay.of_opposite` proves the scalar estimate used by `BoundedInnerEvaluations.bounds` in the Archimedean induction in stages for AGIKMS, Theorem 1.8.1 and §§2.1–2.3. For the Borel measurable structure it suffices that the opposite subgroup in the Jacquet cell be the opposite radical of $P$ and that the long representative $k$ be compact. In particular, `GenericCell.outerDecay` applies to every generic cell in this model. The estimate uses the cell's given Haar measure.

Take the Weyl lift from $P$ to its opposite represented by the identity. Conjugation $n\mapsto k^{-1}nk$ identifies the cell domain with the group of opposite representatives for the lift. `OuterDecay.cellEquiv` gives this identification as a topological group isomorphism. Push the Haar measure forward along it, then along `complementHomeomorph` to the quotient. The resulting quotient measure satisfies `MeasureLaw` by `measureLaw_quotientHaar` and is finite on compact sets. Left compact invariance of Iwasawa height gives
$$
 H_P((k^{-1}nk)^{-1}) = H_P(n^{-1}k).
$$

The convergence theorem `exists_integrable_inversionCone` gives integrability of the standard scalar weight for parameters sufficiently positive on the inversions. For any fixed shift $\xi$, `exists_cone_sub` gives a depth beyond which $y-\xi$ belongs to the required translated positive cone. Indeed, the trace dual of $\operatorname{Re}\xi$ evaluates on the finite set of positive roots with a common upper bound. Symmetry of the trace form converts this to the needed bound on the shifts of the chamber inequalities.

Take $\xi=\eta+\rho_P$. The weight at $y-\xi$ pulls back to
$$
 \exp\bigl(-\operatorname{Re}((y-\xi)H)-\rho_P(H)\bigr)
 = \exp\bigl(\operatorname{Re}((\eta-y)H)\bigr),\qquad H=H_P(n^{-1}k).
$$
This gives `OuterDecay` independently of estimates on continued inner functionals. Those estimates are a separate hypothesis in `ArchimedeanLevelTopology`, where continuity of evaluation at the group identity is used at each fixed parameter.
