# Inversion of the induced elliptic lifts: proof

`Langlands.Endoscopy.Weighted.liftInversion` proves
[`LiftInversionStatement`](LiftInversion.md). The conventions are those of
[`EndoscopicLifts`](EndoscopicLifts.md): $A$ and $B$ are `fixedG` and
`fixedM`, `Lift` is the image of $sB$ in $T/A$, and `D.inverse` replaces
$s$ by $s^{-1}$, keeps every other subgroup and sets the induced centre at
a lift $q$ of $s^{-1}B/A$ to be the induced centre of `D` at
`uninvert q`.

**The root test.** `isOrdinaryCenter_inv` compares the two sides of
`IsOrdinaryCenter` at $t$ and $t^{-1}$. For a homomorphism
$\alpha\colon T\to\mathbb C^\times$ one has $\alpha(t^{-1})=\alpha(t)^{-1}$,
which is $1$ exactly when $\alpha(t)=1$. Rewriting with this equivalence
makes the two conditions identical; the subgroups $U$, $Z$ and the set
$\Phi$ are untouched.

**The quotient coset.** `invert` and `uninvert` both invert the coordinate
in $T/A$, so `uninvert_invert` and `invert_uninvert` are
$(x^{-1})^{-1}=x$ on the underlying classes. They form the equivalence
`LiftCoset.invertEquiv`, which gives `invert_bijective`. Since the class
of $s^{-1}$ is the inverse of the class of $s$ in $T/A$, `invert_base`
holds by definition.

**Induced centres, indices and coefficients.** By the definition of
`EndoscopicLifts.inverse`, the induced centre of `D.inverse` at
`invert q` is the induced centre of `D` at `uninvert (invert q) = q`
(`inverse_induced_invert`). The comparison subgroup `G` is the same for
both data, so the ellipticity tests at $q$ and at `invert q` coincide.
`invertElliptic` is therefore the restriction of `invertEquiv` to the
elliptic subtypes, built with `Equiv.subtypeEquiv`; its value on $q$ is
`invert q.val` by definition. The ambient index of `invertElliptic q` is
the index of `G` in the same induced centre as for $q$
(`ambientIndex_invertElliptic`). The Levi index uses `M` and `M'`, which
`D.inverse` keeps, so `coefficient_invertElliptic` follows by dividing.

**The base.** If the base of `D` is elliptic, `inverse_induced_base`
shows that the induced centre of `D.inverse` at its base equals that of
`D` at its base. This supplies the ellipticity proof `h'` for the base of
`D.inverse`, and `invert_base` gives
`invertElliptic (D.base h) = D.inverse.base h'`
(`invertElliptic_base`). Any two proofs of ellipticity give the same
element of the subtype.

**The sums.** The `Fintype` instances on the two elliptic types are
arbitrary. For $q$ elliptic for `D` the summands agree:
the coefficient of `invertElliptic q` is that of $q$, and
$S'(\mathrm{invertElliptic}\,q)=S(q)$ by hypothesis. `Fintype.sum_equiv`
along `invertElliptic` then identifies the full sums; it accepts
independent `Fintype` instances on the two sides. For the sums with the
base deleted, `Finset.sum_erase_eq_sub` writes each as the full sum minus
the base term. The full sums agree, and the base term of `D` equals the
term of `D.inverse` at `invertElliptic (D.base h)`, which is the base of
`D.inverse` by the previous paragraph. The decidable equality used by
`Finset.erase` is the classical one, as in the statement.

The proof uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.
