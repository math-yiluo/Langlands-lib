# Restriction of the moved class integral

`Langlands.Endoscopy.Weighted.Unramified.classRestriction` proves
[`ClassRestrictionStatement`](ClassRestriction.md). It applies the change of
quotient in Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§4.4, p. 145, (2)–(3), to one surviving class. The component index is
handled separately in `ClassDescent.component`.

Write $H$ for the ambient group, $S$ for `D.moved q`, $K$ for `A.U.K`
and $T$ for the stabilizer of $X$ in the smaller group $G$. The comparison
and realization hypotheses let `ClassDescent.UnitData.move` express
`C.integral q` as the original discriminant factor times the integral of
`A.after` on $S\backslash H$ with measure `A.moved.ν`. The change of
representative accounts for the inverse character in `C.integral q`.
It also gives integrability on this quotient.

The proof now applies [`unitRestriction`](UnitRestrictionProof.md) to the
closed embedding $e:G\to H$. By definition $S$ lies in the centralizer of
`D.ϕ q`, and the hypothesis $S=e(T)$ identifies the two stabilizers.
`moved_trivial` gives triviality of the character on $S$. Since `moved_mem`
puts $S$ in the Levi, `A.left` gives left invariance of the weight under
$S$. The ambient integrand is measurable by `A.locallyConstant`.

The support hypothesis restricts the conjugating elements to $e(G)K$.
The unit test on $e(d)$ is $1_k(d^{-1}\cdot X)$ by hypothesis. Triviality
of the character on $K$ and right invariance of the weight allow the
compact average in `unitRestriction` to retain exactly the product of the
orbit test and `restrictedWeight` on $T\backslash G$. The measures in
`A.moved_measures` and `m.compat` are compatible with their respective
quotient maps. The two subgroup measures have equal pushforwards to $H$,
and $K$ and $e^{-1}(K)$ each have mass one. Thus the restricted integral
uses `m.ν` with coefficient one. Multiplying the integral equality by the
same `twistedDiscriminantFactor F A.σ` proves the claim.
