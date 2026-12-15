# Finite expansion by separation and continuation

`kpThetaWhittakerExpansionProperties_of` derives the finite expansion of Kazhdan and Patterson, *Metaplectic forms*, §II.2, p. 119, for a restricted product cover with finite coefficient group. It uses continuity of the given residues in positive rank and three properties of the place-set Jacquet integrals. These are the expansion in the chamber of absolute convergence, separation of the torus cosets, and holomorphy on flat families. `kpThetaWhittakerExpansionStatement_of` specializes to the Hilbert symbol cover, obtaining the continuity input from `kpThetaResidueContinuity` in successor rank. In rank zero that input is vacuous.

## Construction

Take the union of the three finite sets of places supplied by the three properties. For any finite `S` containing the union, the expansion gives finiteness of the quotient `Q = KPPlaceSetTorusCosets D H S`. Let `η_q` be the representative given by `Quotient.out`. Write `W` for the Borel Whittaker coefficient at the identity and `Λ_S` for `kpPlaceSetWhittakerIntegral` with the place-set cover.

Separation gives a pair `f₀^q, f^q` for each `q`, satisfying the section, summation, tensor and spherical conditions of the expansion. Its Jacquet integral at `η_q` is nonzero at parameter zero. At each other representative its integral vanishes for every flat parameter. Set

\[
 C(q)=\frac{W(\theta f_0^q)}{\Lambda_S(\eta_q,f^q)}.
\]

For `x` in the place-set torus, let `q` be its coset. Then `x η_q⁻¹` lies in the place-set subgroup of the chosen maximal abelian product. Define

\[
 c_S(x)=(\omega'\delta_B^{1/2})(x\eta_q^{-1})^{-1} C(q)
\]

there, and set it to zero elsewhere. Left multiplication by an element of this subgroup preserves `q`, so multiplicativity gives the transformation law. The value at `η_q` is `C(q)`.

## The identity before taking the residue

Fix any admissible pair `f₀, f`. For their flat families and those of the separating sections, write

\[
 e_q(z)=\Lambda_S(\eta_q,f_z^q),\qquad L_q(z)=\Lambda_S(\eta_q,f_z),\qquad
 M_a(z)=W(\mathrm{Eis}(z,a)).
\]

In the convergence chamber a common family of coefficients `c_z(q)` gives `M_{f₀} = ∑_q c_z(q) L_q` and `M_{f₀^q} = c_z(q) e_q` by separation. Multiply out to eliminate these coefficients. The resulting identity is

\[
 \Big(\prod_q e_q\Big)M_{f_0}
 -\sum_q\Big(\prod_{q'\ne q} e_{q'}\Big)L_q M_{f_0^q}=0.
\]

This argument allows zeros of `e_q` in the convergence chamber. Lean indexes the first term and the remaining terms together by `Option Q`.

The region `Ω` where `l + Re z` is strictly decreasing is open and convex by `isOpen_convex_setOf_strictAnti_add_re`. It contains the nonempty open convergence chamber. It also contains zero since exceptionality gives `n (l i − l j) = 1` for adjacent indices. All the `e_q` and `L_q` are holomorphic on `Ω`. By `kpSmoothWhittakerLimit` the functions `M_a` satisfy `RegularOffDivisors` on the common open dense domain `U`. Apply `eqOn_zero_of_regularOffDivisors` to deduce the identity on `Ω ∩ U`.

## Passage to the limit

Multiply the identity by the reciprocal product of the unshifted completed factors from `IsKPExceptionalResidue`. Along the nontrivial residue filter, the parameter eventually lies in `Ω ∩ U`. The normalized `M_a` tend to `W(θ a)` by `kpSmoothWhittakerLimit`. Continuity gives the values of the Jacquet integrals at zero, where flat translation in parameter recovers the original sections. Uniqueness of limits gives the same identity with these values and residue coefficients. Now `∏_q e_q(0)` is nonzero by separation, so cancellation yields

\[
 W(\theta f_0)=\sum_q C(q)L_q(0)=\sum_q c_S(\eta_q)\Lambda_S(\eta_q,f).
\]
