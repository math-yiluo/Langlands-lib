# Corrected Galois transport of integral sections

Let $C$ be a geometric chart realizing the transport $t$, let $M$ be an
origin model with split special chart $S$, and let $\sigma$ realize the
operator $\tau$. Write $H=C.\mathrm{point}(h)$ for a point of the chart
torus and put $a=H\sigma(H)^{-1}$. The corrected action on geometric points
is
\[
  g \longmapsto a\,\sigma(g)\,a^{-1}.
\]
If $t$ fixes the position $v$ and $h$ shifts $v$ to the origin,
`Chart.OriginModel.correctedGalois` is the resulting endomorphism of the
group of integral sections. `isGaloisImage_correctedGalois` gives this
formula on the generic fibre.

The construction supplies two hypotheses of the comparison in
`FacetOriginGaloisComparison`. It works for arbitrary realized tame
operators, including those with nontrivial residue action.

## Lifting the torus

`exists_isGaloisImage_torus` assumes a homomorphism $\Phi$ on geometric
points of the special fibre. For each torus point $z$, it requires a torus
point $z'$ representing $\Phi(S.\mathrm{point}(z))$ such that for all
weights $\chi$,
\[
   \tau.\mathrm{gamma}\big(\chi(z)\big)=(t.\mathrm{weight}(\tau)\chi)(z').
\]
Here characters are identified by the chart coordinates. The result gives
integral sections $x,y$ with reductions $S.\mathrm{point}(z)$ and
$\Phi(S.\mathrm{point}(z))$, related on the generic fibre by the corrected
action. This part allows any $h$ in the chart torus.

Reduction on units of the valuation ring of the separable closure is
surjective, since any lift of a nonzero residue is a unit. Projectivity of
the character lattice over $\mathbb Z$ lifts the entire evaluation
homomorphism of $z$ to those units. The split torus evaluation theorem
`EquivariantCharacterValueDescent.exists_characterValue_eq` realizes the
lift by a point $b$. The torus clause of `Chart.Realizes` gives a point
$b'$ representing $\sigma(C.\mathrm{point}(b))$. By
`OriginCoords.reduces_galois` and bijectivity of the weight transport, the
character values of $b'$ reduce to those of $z'$. Applying `M.torus` to
both points and using `SplitChart.torus_ext` gives the required reductions.
The correction $a$ commutes with $C.\mathrm{point}(b')$ because both $H$
and $\sigma(H)$ belong to the chart torus.

## Preservation of integral sections

`exists_isGaloisImage` verifies both conditions in `M.mem_integralPoints`.
For a character, the inner conjugation cancels. The identification of
sections with coefficient points agrees with `baseChangeCoeffEquiv`.
Consequently `rationalCharacterEval_rationalConjugate` expresses the new
value as $\sigma$ applied to the value of the inversely transported
character. Integrality follows from `OriginCoords.reduces_galois`.

On Lie vectors put $U(X)=\operatorname{Ad}(a)\sigma(X)$. This map is
surjective, and `OriginCoords.adjoint_shift` gives
\[
  U(\operatorname{Ad}(H)Y)=\operatorname{Ad}(H)\sigma(Y).
\]
By `Chart.Shift.splitBound_iff` and `Chart.Realizes.position_iff`, $U(X)$
satisfies the depth zero bound at the origin exactly when $X$ does.
Naturality and conjugation of the adjoint action give
\[
  \operatorname{Ad}(a\sigma(g)a^{-1})U(X)=U(\operatorname{Ad}(g)X).
\]
Thus the lattice condition for the corrected image follows from the one for
$g$. The integral section above this generic image is unique by injectivity
of `integralPointMap`. Applying `integralGalois` to the resulting existence
lemma defines the homomorphism.
